/*
 * Copyright (c) 2026 LeanVHDL Contributors.
 * Authors: LeanVHDL Contributors
 * SPDX-License-Identifier: GPL-3.0-only
 *
 * Optional OpenSSL 3 bindings for the trusted VHDL protection host.
 * Lean owns the input buffers. EVP owns the algorithms, padding, random
 * generation and verification. No path, library or command is selected
 * by an input file. Failures carry no key material or provider details.
 */

#include <lean/lean.h>
#include <limits.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <openssl/provider.h>
#include <openssl/rand.h>
#include <openssl/rsa.h>

static lean_obj_res failure(void) {
    ERR_clear_error();
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("PROTECT operation failed")));
}

/* The session key has the data cipher's exact length. */
LEAN_EXPORT lean_obj_res leanvhdl_session_key(uint8_t length) {
    lean_object *key = lean_alloc_sarray(1, length, length);
    if (RAND_priv_bytes(lean_sarray_cptr(key), length) == 1)
        return lean_io_result_mk_ok(key);
    lean_dec(key);
    return failure();
}

/* CBC data carries its IV as the first block, including wrapped keys.
 * The method index is private to the Lean binding. */
static bool cbc(EVP_CIPHER *method, lean_object *key, lean_object *data,
                lean_object *out, bool encrypt) {
    const size_t size = lean_sarray_size(data);
    const int iv_len = EVP_CIPHER_get_iv_length(method);
    if (iv_len <= 0 || (!encrypt && size <= (size_t)iv_len) ||
        lean_sarray_size(key) != (size_t)EVP_CIPHER_get_key_length(method))
        return false;
    unsigned char *src = lean_sarray_cptr(data);
    unsigned char *dst = lean_sarray_cptr(out);
    unsigned char *iv = encrypt ? dst : src;
    if (encrypt && RAND_bytes(iv, iv_len) != 1) return false;
    const int skip = encrypt ? 0 : iv_len;
    const int prefix = encrypt ? iv_len : 0;
    EVP_CIPHER_CTX *ctx = EVP_CIPHER_CTX_new();
    int written = 0, tail = 0;
    bool ok = ctx &&
        EVP_CipherInit_ex2(ctx, method, lean_sarray_cptr(key), iv, encrypt, NULL) == 1 &&
        EVP_CipherUpdate(ctx, dst + prefix, &written, src + skip, (int)size - skip) == 1 &&
        EVP_CipherFinal_ex(ctx, dst + prefix + written, &tail) == 1;
    EVP_CIPHER_CTX_free(ctx);
    if (ok) lean_sarray_set_size(out, prefix + written + tail);
    return ok;
}

/* The optional legacy provider lives only in this operation's library
 * context. Loading it cannot change the defaults for other Lean clients. */
LEAN_EXPORT lean_obj_res leanvhdl_cbc(b_lean_obj_arg key, b_lean_obj_arg data,
                                    uint8_t method, uint8_t encrypt) {
    static const char *names[] = {"AES-128-CBC", "AES-192-CBC", "AES-256-CBC", "DES-CBC"};
    size_t size = lean_sarray_size(data);
    if (method >= 4 || size > INT_MAX - 2 * EVP_MAX_BLOCK_LENGTH) return failure();
    OSSL_LIB_CTX *lib = OSSL_LIB_CTX_new();
    if (!lib) return failure();
    OSSL_PROVIDER *provider = OSSL_PROVIDER_load(lib, method == 3 ? "legacy" : "default");
    EVP_CIPHER *algorithm = provider ? EVP_CIPHER_fetch(lib, names[method], NULL) : NULL;
    size_t capacity = size + 2 * EVP_MAX_BLOCK_LENGTH;
    lean_object *out = lean_alloc_sarray(1, 0, capacity);
    bool ok = algorithm && cbc(algorithm, key, data, out, encrypt);
    EVP_CIPHER_free(algorithm);
    if (provider) OSSL_PROVIDER_unload(provider);
    OSSL_LIB_CTX_free(lib);
    if (ok) return lean_io_result_mk_ok(out);
    OPENSSL_cleanse(lean_sarray_cptr(out), capacity);
    lean_dec(out);
    return failure();
}

/* A host provides in-memory PEM keys. Never prompt for a passphrase. */
static int no_password(char *buf, int size, int rw, void *user) {
    (void)buf; (void)size; (void)rw; (void)user;
    return 0;
}

static EVP_PKEY *rsa_key(lean_object *pem, bool private_key) {
    if (lean_sarray_size(pem) > INT_MAX) return NULL;
    BIO *bio = BIO_new_mem_buf(lean_sarray_cptr(pem), (int)lean_sarray_size(pem));
    if (!bio) return NULL;
    EVP_PKEY *key = private_key ? PEM_read_bio_PrivateKey(bio, NULL, no_password, NULL)
                                : PEM_read_bio_PUBKEY(bio, NULL, no_password, NULL);
    BIO_free(bio);
    if (key && EVP_PKEY_is_a(key, "RSA")) return key;
    EVP_PKEY_free(key);
    return NULL;
}

/* Use the RFC 2437 OAEP profile for recipient session keys. */
LEAN_EXPORT lean_obj_res leanvhdl_rsa(b_lean_obj_arg pem, b_lean_obj_arg data,
                                    uint8_t encrypt) {
    EVP_PKEY *key = rsa_key(pem, !encrypt);
    if (!key) return failure();
    EVP_PKEY_CTX *ctx = EVP_PKEY_CTX_new(key, NULL);
    const int capacity = EVP_PKEY_get_size(key);
    size_t len = capacity > 0 ? (size_t)capacity : 0;
    lean_object *out = lean_alloc_sarray(1, 0, len);
    bool ok = ctx && len &&
        (encrypt ? EVP_PKEY_encrypt_init(ctx) : EVP_PKEY_decrypt_init(ctx)) > 0 &&
        EVP_PKEY_CTX_set_rsa_padding(ctx, RSA_PKCS1_OAEP_PADDING) > 0 &&
        (encrypt ? EVP_PKEY_encrypt : EVP_PKEY_decrypt)(ctx, lean_sarray_cptr(out), &len,
            lean_sarray_cptr(data), lean_sarray_size(data)) > 0;
    EVP_PKEY_CTX_free(ctx);
    EVP_PKEY_free(key);
    if (ok) {
        lean_sarray_set_size(out, len);
        return lean_io_result_mk_ok(out);
    }
    if (capacity > 0) OPENSSL_cleanse(lean_sarray_cptr(out), capacity);
    lean_dec(out);
    return failure();
}

/* The standard's two historical digest names are opt-in at the Lean
 * boundary. OpenSSL signs and verifies the whole plaintext. */
LEAN_EXPORT lean_obj_res leanvhdl_signature(b_lean_obj_arg pem, b_lean_obj_arg data,
    b_lean_obj_arg signature, uint8_t digest, uint8_t sign) {
    EVP_PKEY *key = rsa_key(pem, sign);
    if (!key) return failure();
    const EVP_MD *md = digest == 0 ? EVP_sha256() : digest == 1 ? EVP_sha1() : EVP_md5();
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    lean_object *out = NULL;
    unsigned char *msg = lean_sarray_cptr(data);
    size_t len = lean_sarray_size(data);
    if (ctx && sign && EVP_DigestSignInit(ctx, NULL, md, NULL, key) == 1) {
        size_t n = 0;
        if (EVP_DigestSign(ctx, NULL, &n, msg, len) == 1) {
            out = lean_alloc_sarray(1, 0, n);
            if (EVP_DigestSign(ctx, lean_sarray_cptr(out), &n, msg, len) == 1)
                lean_sarray_set_size(out, n);
            else { lean_dec(out); out = NULL; }
        }
    } else if (ctx && !sign && EVP_DigestVerifyInit(ctx, NULL, md, NULL, key) == 1 &&
               EVP_DigestVerify(ctx, lean_sarray_cptr(signature), lean_sarray_size(signature),
                                msg, len) == 1) {
        out = lean_alloc_sarray(1, 0, 0);
    }
    EVP_MD_CTX_free(ctx);
    EVP_PKEY_free(key);
    return out ? lean_io_result_mk_ok(out) : failure();
}
