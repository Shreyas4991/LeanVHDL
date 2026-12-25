/-
Copyright (c) 2026 LeanVHDL Contributors. All rights reserved.
SPDX-License-Identifier: GPL-3.0-only
Authors: LeanVHDL Contributors
-/

import LeanVHDL.VHDLFrontEnd.CST

/-!
# Language help for embedded VHDL

Reserved words get a short explanation of their role in the surrounding
syntax. Predefined names have a separate glossary for use only after the
resolver has identified a declaration in STD.STANDARD.
-/

namespace LeanVHDL.Editor

open VHDLFrontEnd

/-- Design units, library visibility and interfaces. -/
private def designWord : String → Option String
  | "entity" => some "Declares a design's interface. Generics configure it and ports connect it to other designs."
  | "architecture" => some "Describes how an entity behaves or how its instances are connected."
  | "of" => some "Names the entity implemented by an architecture, or the element type of an array or file."
  | "library" => some "Makes a logical library name available to the following design unit."
  | "use" => some "Makes declarations from a selected package available by their simple names."
  | "context" => some "Declares or references a reusable set of library, use and context clauses."
  | "package" => some "Groups declarations such as types, constants and subprograms for reuse."
  | "body" => some "Supplies implementations and private declarations for a package or protected type."
  | "component" => some "Declares an interface for instances that can be bound to an entity later."
  | "configuration" => some "Selects architectures and bindings for instances in a design hierarchy."
  | "generic" => some "Declares parameters supplied when a design or template is instantiated."
  | "port" => some "Declares the signals through which an entity, component or block communicates."
  | "map" => some "Associates formal names with actual values or signals. In `a => b`, `a` is the formal."
  | "in" => some "An input. The design can read the value supplied by the caller."
  | "out" => some "An output. VHDL-2008 also allows an entity to read its own output ports."
  | "inout" => some "A bidirectional interface that can both read and drive a signal."
  | "buffer" => some "A readable output port with restrictions on its sources."
  | "linkage" => some "A port used for connections across a boundary with no specified signal direction."
  | "open" => some "Leaves an interface unconnected or uses its default where the interface permits it."
  | "all" => some "Selects all declarations in a use clause, all relevant signals in a sensitivity list, or the object designated by an access value."
  | _ => none

/-- Object, type and subprogram declarations. -/
private def declarationWord : String → Option String
  | "signal" => some "Declares a signal. A signal assignment schedules an update for a later simulation cycle."
  | "variable" => some "Declares storage updated immediately by `:=`. Process variables retain their values across waits."
  | "constant" => some "Declares a value that stays fixed after initialization."
  | "shared" => some "Declares a variable shared between processes. VHDL-2008 requires a protected type."
  | "protected" => some "Defines an object whose methods serialize access to its private state."
  | "type" => some "Introduces a distinct VHDL type."
  | "subtype" => some "Names an existing type with optional constraints or a resolution indication."
  | "array" => some "Defines an indexed collection of elements of one subtype."
  | "record" => some "Defines a composite type with named fields, each with its own subtype."
  | "range" => some "Specifies bounds and direction. The `'range` attribute retrieves an existing range."
  | "to" => some "Forms an ascending range with inclusive bounds, such as `0 to 7`."
  | "downto" => some "Forms a descending range with inclusive bounds, such as `7 downto 0`."
  | "units" => some "Defines the primary unit and scaled units of a physical type."
  | "access" => some "Defines a type whose values designate allocated objects or are `null`."
  | "new" => some "Allocates an object or instantiates a generic package or subprogram."
  | "alias" => some "Introduces another name for an existing object or declaration."
  | "attribute" => some "Declares a named property or specifies its value for a design element."
  | "file" => some "Declares a file type, a file object or a file parameter."
  | "function" => some "Defines a subprogram that returns a value for use in an expression."
  | "procedure" => some "Defines a subprogram called as a statement. It can pass results back through parameters."
  | "parameter" => some "Introduces the formal parameters of a subprogram."
  | "pure" => some "Restricts a function's dependence on external state. Functions are pure by default."
  | "impure" => some "Allows a function to depend on state outside its arguments, such as simulation time."
  | "return" => some "Specifies a function's result subtype or exits a subprogram, supplying a result for a function."
  | "group" => some "Declares a group of named design elements or the template describing its members."
  | "label" => some "Identifies statement labels as a class of design elements."
  | "literal" => some "Identifies enumeration literals as a class of design elements."
  | _ => none

/-- Signal scheduling, process suspension and simulation diagnostics. -/
private def simulationWord : String → Option String
  | "after" => some "Schedules a signal update relative to the current simulation time. `after 2 ns` schedules it two nanoseconds later. The process continues immediately."
  | "process" => some "Runs sequential statements concurrently with other processes. A sensitivity list causes an implicit wait at the end."
  | "postponed" => some "Runs a process after ordinary processes have settled at the current simulation time."
  | "wait" => some "Suspends the current process. Use `on` for events, `until` for a condition or `for` for a timeout. A bare `wait;` suspends indefinitely."
  | "on" => some "Lists signals whose events can wake a suspended process."
  | "until" => some "Gives a condition checked when a relevant signal has an event during a wait."
  | "transport" => some "Propagates scheduled transitions without inertial pulse rejection."
  | "inertial" => some "Filters short pulses. By default the rejection limit is the delay of the first waveform element."
  | "reject" => some "Sets the pulse rejection limit for an inertial signal assignment."
  | "unaffected" => some "Leaves the driver's scheduled transactions unchanged for this alternative."
  | "force" => some "Overrides the effective or driving value of a signal until release."
  | "release" => some "Removes a forced signal value and restores normal signal updates."
  | "guarded" => some "Enables a concurrent assignment while the enclosing block's guard is true."
  | "bus" => some "Declares a guarded signal that is resolved even when all drivers disconnect."
  | "register" => some "Declares a guarded signal that retains its value when all drivers disconnect."
  | "disconnect" => some "Specifies how long a guarded signal's driver remains connected after its guard becomes false."
  | "assert" => some "Checks a Boolean condition and reports a violation if the condition is false."
  | "report" => some "Emits a message or supplies the message for a failed assertion."
  | "severity" => some "Sets the diagnostic level to `note`, `warning`, `error` or `failure`."
  | _ => none

/-- Statement structure and alternatives. -/
private def controlWord : String → Option String
  | "is" => some "Introduces the definition, declarative part or alternatives of a construct."
  | "begin" => some "Starts the statement part after any declarations."
  | "end" => some "Closes the current construct."
  | "block" => some "Groups concurrent statements with local declarations and an optional guard."
  | "generate" => some "Creates concurrent statements during elaboration according to a static condition or range."
  | "for" => some "Specifies an iteration range, a wait timeout or a configuration binding."
  | "loop" => some "Repeats a sequence of statements."
  | "while" => some "Repeats a loop while its condition is true, testing before each iteration."
  | "next" => some "Skips the rest of the current iteration of a loop."
  | "exit" => some "Leaves a loop, optionally when a condition holds."
  | "if" => some "Chooses a branch according to a condition."
  | "then" => some "Introduces the statements executed when the condition is true."
  | "elsif" => some "Tests another condition if no earlier branch was taken."
  | "else" => some "Selects an alternative when the preceding condition is false."
  | "case" => some "Chooses an alternative according to the value of an expression."
  | "when" => some "Specifies a condition or a choice for an alternative."
  | "with" => some "Introduces the expression that controls a selected assignment."
  | "select" => some "Chooses an assignment alternative by matching the selector against its choices."
  | "others" => some "Covers the choices or elements left unspecified by previous alternatives."
  | "null" => some "Performs no action as a statement, denotes an empty access value or specifies a null transaction."
  | _ => none

/-- Operators and verification vocabulary reserved by the VHDL lexer. -/
private def operatorWord : String → Option String
  | "abs" => some "Computes the absolute value of a number."
  | "mod" => some "Computes a modulus. A nonzero result has the sign of the divisor."
  | "rem" => some "Computes a remainder. A nonzero result has the sign of the dividend."
  | "not" => some "Applies logical negation, element by element for a vector."
  | "and" => some "Logical AND. Both inputs must be true for a Boolean result of true."
  | "or" => some "Logical OR. At least one input must be true for a Boolean result of true."
  | "xor" => some "Exclusive OR. Two Boolean inputs give true when they differ."
  | "nand" => some "Logical negation of AND."
  | "nor" => some "Logical negation of OR."
  | "xnor" => some "Logical negation of exclusive OR."
  | "sll" => some "Logical shift left. Vacated positions receive the element type's leftmost value."
  | "srl" => some "Logical shift right. Vacated positions receive the element type's leftmost value."
  | "sla" => some "Arithmetic shift left. Vacated positions repeat the rightmost element."
  | "sra" => some "Arithmetic shift right. Vacated positions repeat the leftmost element."
  | "rol" => some "Rotates left, wrapping elements from the left end to the right end."
  | "ror" => some "Rotates right, wrapping elements from the right end to the left end."
  | "assume" | "assume_guarantee" | "cover" | "default" | "fair" | "property" | "restrict"
  | "restrict_guarantee" | "sequence" | "strong" | "vmode" | "vprop" | "vunit" =>
    some "Reserved for verification constructs in VHDL-2008."
  | _ => none

/-- Prefer the actual role of a word when it has several common uses. -/
private def contextualWord (kind : CST.Kind) (word : String) : Option String :=
  match kind, word with
  | .instantiation, "entity" => some "Instantiates an entity directly. The selected name identifies the design to connect here."
  | .waitStmt, "for" => some "Sets the timeout for this wait, measured from the instant the process suspends."
  | .loopStmt, "for" => some "Runs the loop once for each value in the discrete range, in range order."
  | .forGenerate, "for" => some "Elaborates one copy of the generated statements for each value in the range."
  | .loopStmt, "in" | .forGenerate, "in" => some "Introduces the range of values taken by the iteration parameter."
  | .portMap, "port" => some "Connects the instance's formal ports to actual signals or expressions in the enclosing design."
  | .genericMap, "generic" => some "Supplies actual values for the formal generics of this instance."
  | .conditionalWaveform, "when" => some "Selects the preceding waveform if this condition is true."
  | .caseAlternative, "when" => some "Introduces the choices that select this alternative."
  | .ifGenerate, "if" => some "Selects a branch to elaborate using a static condition."
  | .nullStmt, "null" => some "Performs no action. Use it when an alternative intentionally does nothing."
  | _, _ => none

/-- Only reserved-word tokens can use this glossary. Strings and extended
identifiers may contain identical text. -/
def keywordHelp? (kind : CST.Kind) (token : CST.Token) : Option String := do
  guard (token.kind == .keyword)
  let word := token.canonical
  let text ← contextualWord kind word <|> designWord word <|> declarationWord word <|>
    simulationWord word <|> controlWord word <|> operatorWord word
  return s!"`{word}`\n\n{text}"

/-- Physical units in the predefined TIME type. -/
private def timeUnit : String → Option String
  | "fs" => some "Femtosecond, the primary unit of TIME."
  | "ps" => some "Picosecond, equal to 1,000 femtoseconds."
  | "ns" => some "Nanosecond, equal to 1,000 picoseconds."
  | "us" => some "Microsecond, equal to 1,000 nanoseconds."
  | "ms" => some "Millisecond, equal to 1,000 microseconds."
  | "sec" => some "Second, equal to 1,000 milliseconds."
  | "min" => some "Minute, equal to 60 seconds."
  | "hr" => some "Hour, equal to 60 minutes."
  | _ => none

/-- Describe common declarations from STD.STANDARD, including the simulation
clock defined in IEEE 1076-2008 §16.3. The caller checks declaration identity. -/
def standardHelp? (name : String) : Option String := do
  let text ← match name with
    | "now" => some ("```vhdl\nimpure function NOW return DELAY_LENGTH;\n```\n\n" ++
        "Returns the current simulation time. Delta cycles at the same physical time leave `now` unchanged.")
    | "time" => some "Physical type for simulation times and durations, with units from `fs` to `hr`."
    | "delay_length" => some "The nonnegative values of `TIME`. This is the result subtype of `now`."
    | "boolean" => some "An enumeration with the values `false` and `true`."
    | "true" | "false" => some "A literal of the predefined Boolean type."
    | "bit" => some "A two-valued logic type with literals `'0'` and `'1'`."
    | "character" => some "The predefined character enumeration."
    | "string" => some "A one-dimensional array of characters indexed by positive integers."
    | "integer" => some "The predefined signed integer type."
    | "natural" => some "The integer subtype starting at zero."
    | "positive" => some "The integer subtype starting at one."
    | "real" => some "The predefined floating-point type."
    | "bit_vector" | "boolean_vector" | "integer_vector" | "real_vector" | "time_vector" =>
      some s!"A one-dimensional array of `{(name.dropEnd 7).toString}` values indexed by natural numbers."
    | "severity_level" => some "The diagnostic levels `note`, `warning`, `error` and `failure`, in increasing order."
    | "note" | "warning" | "error" | "failure" => some "A diagnostic level for assertions and report statements."
    | "rising_edge" => some "Tests for a transition from low to high on a signal."
    | "falling_edge" => some "Tests for a transition from high to low on a signal."
    | _ => timeUnit name
  return s!"`STD.STANDARD.{name.toUpper}`\n\n{text}"

end LeanVHDL.Editor
