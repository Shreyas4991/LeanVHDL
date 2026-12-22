/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDLTest.Differential.Ghdl

/-!
# Hierarchy comparison fixtures

The hierarchy examples exercise concurrent statements, drivers, associations,
generate branches and configuration selection. Each case names the expected
result and the entity or configuration to elaborate.
-/

namespace LeanVHDLTest.Differential.Hierarchy

/-- Construct the top entity and architecture for a concurrent statement. -/
private def design (decls statements : String) (ports : String := "") : String :=
  let iface := if ports.isEmpty then "" else s!"      port ({ports});\n"
  s!"\n
    entity t is
{iface}    end;

    architecture a of t is {decls} begin {statements} end;"

/-- A generic leaf with equal input and output widths. -/
private def cell : String :=
  "
  entity c is
    generic(n:positive:=2);
    port(a:in bit_vector(n-1 downto 0);q:out bit_vector(n-1 downto 0));
  end;

  architecture a of c is begin q<=a; end; "

/-- A component implementation with two distinguishable architectures. -/
private def configCell : String :=
  "
  entity c is
    port (a:in bit;q:out bit);
  end;

  architecture first of c is begin q<=a;\
    end;

  architecture latest of c is begin q<=not a;end;"

/-- The component declaration and signals shared by configuration examples. -/
private def configRoot : String :=
  "\n
  entity t is
  end;

  architecture a of t is component c is port(a:in bit;q:out bit);\
    end component;signal x,y:bit;"

/-- A leaf whose generate count reveals which architecture was selected. -/
private def selectCell : String :=
  "
  entity c is
  end;

  architecture first of c is begin chosen:if true generate begin \
    end generate;end;

  architecture latest of c is begin end;"

/-- A generated component array for testing configuration ranges. -/
private def selectRoot : String :=
  "\n
  entity t is
  end;

  architecture a of t is begin g:for i in 0 to 2 generate component \
    c is end component;begin u:c;end generate;end;"

/-- Apply a binding to the specified generate iteration or range. -/
private def configuredBlock (spec : String)
    (binding : String := "for all:c use entity work.c(first);end for;") : String :=
  selectCell ++ selectRoot ++
    s!"configuration selected of t is for a for {spec} {binding} end for;end for;end;"

/-- Record the expected outcome and optional configuration name. -/
private def fixture (label : String) (expected : Expectation) (source : String)
    (top : String := "t") : Fixture :=
  {label, expected, source, top}

/-- Concurrent assignments, processes and drivers. -/
private def statements : List Fixture := [
  fixture "simple assignment" .accept
    (design "" "q <= a after 1 ns;" "a:in bit;q:out bit"),
  fixture "conditional assignment" .accept
    (design "signal a,b,q:bit;" "q <= a when b='1' else b;"),
  fixture "selected assignment" .accept
    (design "signal a,q:bit;" "with a select q <= '1' when '0', '0' when others;"),
  fixture "explicit process" .accept
    (design "signal a,q:bit;" "p:process(all) begin q<=a; end process;"),
  fixture "postponed process" .accept
    (design "signal a,q:bit;" "p:postponed process(a) begin q<=a; end postponed process;"),
  fixture "postponed assignment" .accept
    (design "signal a,q:bit;" "postponed q<=a;"),
  fixture "postponed assertion" .accept
    (design "signal a:bit;" "postponed assert a='0';"),
  fixture "concurrent procedure" .accept
    (design
      "signal a,q:bit; procedure drive(signal x:out bit; y:bit) is begin x<=y; end;"
      "drive(q,a);"),
  fixture "scalar unresolved drivers" .reject
    (design "signal q:bit;" "q<='0'; q<='1';"),
  fixture "resolved drivers" .accept
    ("library ieee;use ieee.std_logic_1164.all;" ++
      design "signal q:std_logic;" "q<='0';q<='1';"),
  fixture "disjoint subelement drivers" .accept
    (design "signal q:bit_vector(1 downto 0);" "q(0)<='0';q(1)<='1';"),
  fixture "overlapping subelement drivers" .reject
    (design "signal q:bit_vector(1 downto 0);" "q(0)<='0';q(0)<='1';"),
  fixture "input cannot be driven" .reject
    (design "" "a<='1';" "a:in bit")
]

/-- Generic and port maps across hierarchy boundaries. -/
private def associations : List Fixture := [
  fixture "direct entity generics" .accept
    (cell ++
      design "signal a,q:bit_vector(2 downto 0);"
      "u:entity work.c(a) generic map(n=>3) port map(a,q);"),
  fixture "default component binding" .accept
    (cell ++
      design
      "component c is generic(n:positive:=2);port(a:in bit_vector(n-1 downto 0);q:out \
        bit_vector(n-1 downto 0));end component;signal a,q:bit_vector(2 downto 0);"
      "u:c generic map(3) port map(a,q);"),
  fixture "named default component ports" .accept
    ("
      entity c is
        port (a:in bit;q:out bit);
      end;

      architecture a of c is begin q<=a;end;" ++
      design "component c is port(q:out bit;a:in bit);end component;signal a,q:bit;"
      "u:c port map(q,a);"),
  fixture "entity input constant" .accept
    ("
      entity c is
        port (a:in bit);
      end;

      architecture a of c is begin end;" ++
      design "" "u:entity work.c port map('1');"),
  fixture "entity input expression" .accept
    ("
      entity c is
        port (a:in bit);
      end;

      architecture a of c is begin end;" ++
      design "signal a,b:bit;" "u:entity work.c port map(a and b);"),
  fixture "open output" .accept
    ("
      entity c is
        port (q:out bit);
      end;

      architecture a of c is begin q<='1';end;" ++
      design "" "u:entity work.c port map(open);"),
  fixture "input default open" .accept
    ("
      entity c is
        port (a:in bit:='1');
      end;

      architecture a of c is begin end;" ++
      design "" "u:entity work.c port map(open);"),
  fixture "required input open" .reject
    ("
      entity c is
        port (a:in bit);
      end;

      architecture a of c is begin end;" ++
      design "" "u:entity work.c port map(open);"),
  fixture "required generic" .reject
    ("
      entity c is
        generic(n:positive);
      end;

      architecture a of c is begin end;" ++
      design "" "u:entity work.c;"),
  fixture "width mismatch" .reject
    (cell ++
      design "signal a,q:bit_vector(2 downto 0);"
      "u:entity work.c generic map(2) port map(a,q);"),
  fixture "unknown named formal" .reject
    (cell ++
      design "signal a,q:bit_vector(1 downto 0);"
      "u:entity work.c port map(missing=>a,q=>q);"),
  fixture "duplicate named formal" .reject
    (cell ++
      design "signal a,q:bit_vector(1 downto 0);"
      "u:entity work.c port map(a=>a,a=>a,q=>q);"),
  fixture "positional after named" .reject
    (cell ++
      design "signal a,q:bit_vector(1 downto 0);" "u:entity work.c port map(a=>a,q);"),
  fixture "opposite directions" .accept
    (cell ++
      design "signal a:bit_vector(0 to 1); signal q:bit_vector(1 downto 0);"
      "u:entity work.c port map(a,q);"),
  fixture "individual inputs" .accept
    ("
      entity c is
        port (p:in bit_vector(1 downto 0));
      end;

      architecture a of c is begin end;" ++
      design "signal a,b:bit;" "u:entity work.c port map(p(0)=>a,p(1)=>b);"),
  fixture "individual unconstrained inputs" .accept
    ("
      entity c is
        port (p:in bit_vector);
      end;

      architecture a of c is begin end;" ++
      design "signal a,b:bit;" "u:entity work.c port map(p(0)=>a,p(1)=>b);"),
  fixture "individual outputs" .accept
    ("
      entity c is
        port (p:out bit_vector(1 downto 0));
      end;

      architecture a of c is begin \
        p<=\"01\";end;" ++
      design "signal a,b:bit;" "u:entity work.c port map(p(0)=>a,p(1)=>b);"),
  fixture "individual association hole" .reject
    ("
      entity c is
        port (p:in bit_vector(1 downto 0):=\"00\");
      end;

      architecture a of c is \
        begin end;" ++
      design "signal a:bit;" "u:entity work.c port map(p(0)=>a);"),
  fixture "individual open" .reject
    ("
      entity c is
        port (p:out bit_vector(1 downto 0));
      end;

      architecture a of c is begin \
        end;" ++
      design "signal a:bit;" "u:entity work.c port map(p(0)=>a,p(1)=>open);"),
  fixture "individual generic" .accept
    ("
      entity c is
        generic(p:bit_vector(1 downto 0));
      end;

      architecture a of c is begin \
        g:if p(0)='1' generate begin end generate;end;" ++
      design "" "u:entity work.c generic map(p(0)=>'1',p(1)=>'0');")
]

/-- Generate statements, guarded blocks and process drivers. -/
private def generates : List Fixture := [
  fixture "descending for generate" .accept
    (design "signal a:bit_vector(2 downto 0);"
      "g:for i in 2 downto 0 generate a(i)<='1';end generate;"),
  fixture "null for generate" .accept
    (design "" "g:for i in 2 to 1 generate begin end generate;"),
  fixture "enum for generate" .accept
    (design "type state is (a,b,c);" "g:for i in state generate begin end generate;"),
  fixture "if elsif else" .accept
    (design "constant n:integer:=2;"
      "g:if n=1 generate begin elsif n=2 generate begin else generate begin end generate;"),
  fixture "if inactive" .accept
    (design "" "g:if false generate begin end generate;"),
  fixture "if dynamic rejected" .reject
    (design "signal s:boolean;" "g:if s generate begin end generate;"),
  fixture "case generate" .accept
    (design "constant n:integer:=2;"
      "g:case n generate when 1=> when 2=> when others=> end generate;"),
  fixture "case overlap" .reject
    (design "constant n:integer:=2;"
      "g:case n generate when 1=> when 1=> when others=> end generate;"),
  fixture "block" .accept
    (design "signal x:bit;"
      "b:block is signal local_value:bit;begin local_value<=x;end block;"),
  fixture "block header" .accept
    (design "signal x:bit;"
      "b:block is generic(n:positive:=2);generic map(3);port(a:in bit);port map(x);\
        signal v:bit_vector(n-1 downto 0);begin end block;"),
  fixture "guarded block" .accept
    ("library ieee;use ieee.std_logic_1164.all;" ++
      design "signal e:boolean;"
      "b:block(e) is signal q:std_logic bus;begin q<=guarded '1';end block;"),
  fixture "unresolved guarded signal" .reject
    (design "signal e:boolean;"
      "b:block(e) is signal q:bit bus;begin q<=guarded '1';end block;"),
  fixture "GUARD cannot have a source" .reject
    (design "signal e:boolean;" "b:block(e) is begin guard<=true;end block;"),
  fixture "no enclosing GUARD" .reject
    (design "signal q:bit;" "q<=guarded '1';"),
  fixture "missing architecture" .reject
    ("
      entity c is
      end;" ++
      design "" "u:entity work.c;"),
  fixture "default most recent architecture" .accept
    ("
      entity c is
      end;

      architecture old of c is begin end;

      architecture latest of c is \
        begin g:if true generate begin end generate;end;" ++
      design "" "u:entity work.c;"),
  fixture "procedure driver" .accept
    (design "signal q:bit;procedure p(signal x:out bit) is begin x<='1';end;"
      "p1:process begin p(q);wait;end process;"),
  fixture "procedure driver conflict" .reject
    (design "signal q:bit;procedure p(signal x:out bit) is begin x<='1';end;"
      "p1:process begin p(q);wait;end process;p2:process begin p(q);wait;end process;")
]

/-- Configuration specifications and declarations. -/
private def bindings : List Fixture := [
  fixture "configuration specification" .accept
    (configCell ++
      configRoot ++
      "for all:c use entity work.c(first);begin u:c port map(x,y);end;"),
  fixture "configuration named instance" .accept
    (configCell ++
      configRoot ++
      "for u:c use entity work.c(first);begin u:c port map(x,y);v:c port map(x,open);end;"),
  fixture "configuration others" .accept
    (configCell ++
      configRoot ++
      "for u:c use entity work.c(first);for others:c use entity work.c(latest);begin u:c \
        port map(x,y);v:c port map(x,open);end;"),
  fixture "configuration open" .accept
    (configCell ++
      configRoot ++
      "for all:c use open;begin u:c port map(x,y);end;"),
  fixture "configuration missing label" .reject
    (configCell ++
      configRoot ++
      "for missing:c use entity work.c(first);begin u:c port map(x,y);end;"),
  fixture "configuration declaration" .accept
    (configCell ++
      configRoot ++
      "begin u:c port map(x,y);end;configuration selected of t is for a for u:c use \
        entity work.c(first);end for;end for;end configuration;") "selected",
  fixture "configuration instantiation" .accept
    (configCell ++
      "configuration selected of c is for first end for;end;" ++
      design "signal x,y:bit;" "u:configuration work.selected port map(x,y);"),
  fixture "configuration interface maps" .accept
    ("
      entity c is
        generic(n:positive);
        port(a:in bit;q:out bit);
      end;architecture a of c \
        is begin q<=a;end;" ++
      design
      "component other is generic(m:positive:=2);port(d:in bit;o:out bit);end component;\
        for all:other use entity work.c(a) generic map(n=>m) port map(a=>d,q=>o);signal \
        x,y:bit;" "u:other port map(x,y);")
]

/-- Inertial associations, entity processes and driver prefixes. -/
private def interfaces : List Fixture := [
  fixture "inertial input name" .accept
    ("
      entity c is
        port (p:in bit);
      end;

      architecture a of c is begin end;" ++
      design "signal x:bit;" "u:entity work.c port map(inertial x);"),
  fixture "inertial input constant" .accept
    ("
      entity c is
        port (p:in bit);
      end;

      architecture a of c is begin end;" ++
      design "" "u:entity work.c port map(p=>inertial '1');"),
  fixture "inertial output rejected" .reject
    ("
      entity c is
        port (p:out bit);
      end;

      architecture a of c is begin end;" ++
      design "signal x:bit;" "u:entity work.c port map(inertial x);"),
  fixture "entity passive process" .accept
    ("
      entity t is
        port (x:in bit);
      begin
        p:process(x) begin assert x='0';end process;
      end;

      architecture a of t is begin end;"),
  fixture "entity active process rejected" .reject
    ("
      entity t is
        port (x:out bit);
      begin
        p:process begin x<='1';wait;end process;
      end;

      architecture a of t is begin end;"),
  fixture "entity active procedure rejected" .reject
    ("
      entity t is
        port (x:out bit);
        procedure drive is begin x<='1';end;
      begin
        drive;
      end;

      architecture a of t is begin end;"),
  fixture "dynamic record target prefix" .accept
    (design
      "type rec is record f:bit;end record;type vec is array(natural range <>) of rec;\
        signal x:vec(0 to 1);signal i:integer range 0 to 1;"
      "p:process begin x(i).f<='1';wait;end process;"),
  fixture "dynamic record prefix conflict" .reject
    (design
      "type rec is record f:bit;end record;type vec is array(natural range <>) of rec;\
        signal x:vec(0 to 1);signal i:integer range 0 to 1;"
      "p:process begin x(i).f<='1';wait;end process;x(0).f<='0';")
]

/-- Block configurations and selected generate alternatives. -/
private def selections : List Fixture := [
  fixture "configuration generate index" .accept
    (configuredBlock "g(1)") "selected",
  fixture "configuration generate range" .accept
    (configuredBlock "g(0 to 1)") "selected",
  fixture "configuration all generate iterations" .accept
    (configuredBlock "g") "selected",
  fixture "configuration generate index outside" .reject
    (configuredBlock "g(3)") "selected",
  fixture "configuration empty block index outside" .reject
    (configuredBlock "g(3)" "") "selected",
  fixture "configuration block use clause" .accept
    ("package p is component c is end component;end;" ++
      selectCell ++
      "

      use work.p.all;

      entity t is
      end;

      architecture a of t is begin u:c;end;configuration \
        selected of t is for a use work.p.all;for all:c use entity work.c(first);end for;\
        end for;end;") "selected",
  fixture "nested component configuration" .accept
    (selectCell ++
      "

      entity d is
      end;

      architecture a of d is component c is end component;begin v:c;end;

      entity t is
      end;

      architecture a of t is component d is end component;begin u:d;end;\
        configuration selected of t is for a for u:d use entity work.d(a);for a for v:c \
        use entity work.c(first);end for;end for;end for;end for;end;") "selected",
  fixture "configuration if alternative" .accept
    (selectCell ++
      "

      entity t is
      end;

      architecture a of t is begin g:if skipped:false generate begin \
        elsif chosen:true generate component c is end component;begin u:c;else \
        fallback:generate begin end generate;end;

      configuration selected of t is for a for \
        g(chosen) for all:c use entity work.c(first);end for;end for;end for;end;") "selected",
  fixture "configuration case alternative" .accept
    (selectCell ++
      "

      entity t is
      end;

      architecture a of t is begin g:case 1 generate when \
        chosen:1=>component c is end component;begin u:c;when fallback:others=>end \
        generate;end;

      configuration selected of t is for a for g(chosen) for all:c use \
        entity work.c(first);end for;end for;end for;end;") "selected"
]

/-- Visibility of later declarations and incremental bindings. -/
private def visibility : List Fixture := [
  fixture "direct entity forward declaration" .reject
    (design "" "u:entity work.c;" ++
      "

      entity c is
      end;

      architecture a of c is begin end;"),
  fixture "direct entity forward architecture" .accept
    ("
      entity c is
      end;" ++
      design "" "u:entity work.c(a);" ++
      "\n\narchitecture a of c is begin end;"),
  fixture "binding specification forward architecture" .accept
    ("
      entity c is
      end;" ++
      design "component c is end component;for all:c use entity work.c(a);" "u:c;" ++
      "\n\narchitecture a of c is begin end;"),
  fixture "default entity declared later" .accept
    (design "component c is end component;" "u:c;" ++
      "

      entity c is
      end;

      architecture a of c is begin end;"),
  fixture "resolved port to unresolved actual" .reject
    ("
      library ieee; use ieee.std_logic_1164.all;

      entity c is
        port (q:out std_logic);
      end;

      architecture a of c is begin q<='0';q<='1';end;

      library ieee; use \
        ieee.std_logic_1164.all;" ++
      design "signal q:std_ulogic;" "u:entity work.c port map(q);q<='0';"),
  fixture "unaffected has no driver" .accept
    (design "signal q:bit;" "q<=unaffected;q<='1';"),
  fixture "incremental generic binding" .accept
    ("
      entity c is
        generic(n:positive:=1);
      end;

      architecture a of c is begin g:for i in 1 \
        to n generate begin end generate;end;

      entity t is
      end;

      architecture a of t is \
        component c is generic(n:positive:=2);end component;for all:c use entity \
        work.c(a) generic map(n=>n);begin u:c;end;

      configuration selected of t is for a \
        for u:c generic map(n=>3);end for;end for;end;") "selected",
  fixture "incremental open port binding" .accept
    (configCell ++
      configRoot ++
      "for all:c use entity work.c(first) port map(a=>'0',q=>open);begin u:c port \
        map(x,y);end;configuration selected of t is for a for u:c port map(q=>q);end for;\
        end for;end;") "selected",
  fixture "incremental nonopen port rejected" .reject
    (configCell ++
      configRoot ++
      "for all:c use entity work.c(first) port map(a=>a,q=>q);begin u:c port map(x,y);\
        end;configuration selected of t is for a for u:c port map(q=>q);end for;end for;\
        end;") "selected",
  fixture "repeated primary entity aspect without maps" .reject
    (configCell ++
      configRoot ++
      "for all:c use entity work.c(first);begin u:c port map(x,y);end;configuration \
        selected of t is for a for u:c use entity work.c(first);end for;end for;end;") "selected"
]

/-- Resolution and multiple sources across port connections. -/
private def drivers : List Fixture := [
  fixture "two resolved ports unresolved actual" .reject
    ("
      library ieee; use ieee.std_logic_1164.all;

      entity c is
        port (q:out std_logic);
      end;

      architecture a of c is begin q<='0';end;

      library ieee; use ieee.std_logic_1164.all;" ++
      design "signal q:std_ulogic;"
      "u:entity work.c port map(q);v:entity work.c port map(q);"),
  fixture "unresolved port resolved actual" .reject
    ("
      library ieee; use ieee.std_logic_1164.all;

      entity c is
        port (q:out std_ulogic);
      end;

      architecture a of c is begin q<='0';q<='1';end;

      library ieee; use \
        ieee.std_logic_1164.all;" ++
      design "signal q:std_logic;" "u:entity work.c port map(q);"),
  fixture "resolved port combines local drivers" .accept
    ("
      library ieee; use ieee.std_logic_1164.all;

      entity c is
        port (q:out std_logic);
      end;

      architecture a of c is begin q<='0';q<='1';end;

      library ieee; use \
        ieee.std_logic_1164.all;" ++
      design "signal q:std_ulogic;" "u:entity work.c port map(q);"),
  fixture "unguarded guarded target" .reject
    ("library ieee;use ieee.std_logic_1164.all;" ++
      design "signal q:std_logic bus;" "q<='1';"),
  fixture "concurrent null waveform rejected" .reject
    ("library ieee;use ieee.std_logic_1164.all;" ++
      design "signal enable:boolean;"
      "b:block(enable) is signal q:std_logic bus;begin q<=guarded null;end block;"),
  fixture "two undriven output ports" .reject
    ("
      entity c is
        port (q:out bit);
      end;

      architecture a of c is begin end;" ++
      design "signal q:bit;" "u:entity work.c port map(q);v:entity work.c port map(q);"),
  fixture "unbound invalid input" .reject
    (design "component c is port(d:in bit);end component;" "u:c port map(42);"),
  fixture "component with missing architecture" .reject
    ("entity c is
      end;" ++ design "component c is end component;" "u:c;"),
  fixture "two unbound output ports" .accept
    (design "component c is port(q:out bit);end component;signal q:bit;"
      "u:c port map(q);v:c port map(q);")
]

/-- Component visibility, generate labels and inertial syntax. -/
private def syntaxCases : List Fixture := [
  fixture "component visible only in configuration" .accept
    ("package p is component c is end component;end;" ++
      selectCell ++
      "

      entity t is
      end;

      architecture a of t is begin u:component work.p.c;end;\
        configuration selected of t is for a use work.p.all;for all:c use entity \
        work.c(first);end for;end for;end;") "selected",
  fixture "duplicate generate alternative labels" .reject
    (design ""
      "g:if chosen:true generate begin elsif chosen:false generate begin end generate;"),
  fixture "generate body end label" .accept
    (design ""
      "g:if chosen:true generate begin end chosen;else skipped:generate begin end \
        skipped;end generate g;"),
  fixture "wrong generate body end label" .reject
    (design "" "g:if chosen:true generate begin end wrong;end generate;"),
  fixture "inertial function actual rejected" .syntaxError
    (design
      "function identity(n:integer) return integer is begin return n;end;constant \
        n:integer:=identity(inertial 1);" ""),
  fixture "inertial generic actual rejected" .syntaxError
    ("
      entity c is
        generic(n:integer);
      end;

      architecture a of c is begin end;" ++
      design "" "u:entity work.c generic map(inertial 1);")
]

/-- The full hierarchy suite in stable order for filtering and diagnostics. -/
def cases : List Fixture :=
  statements ++ associations ++ generates ++ bindings ++ interfaces ++ selections ++
    visibility ++ drivers ++ syntaxCases

end LeanVHDLTest.Differential.Hierarchy
