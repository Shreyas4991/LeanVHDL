/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/


import LeanVHDLTest.Simulation.Initialization
import LeanVHDLTest.Simulation.LanguageCalls
import LeanVHDLTest.Simulation.PortConversions

/-!
# Group, linkage and generic configuration examples

These designs isolate constituent counts, association-only ports and
instantiation-specific type bindings. The top-level configuration changes
one instance while leaving a sibling of the same component untouched.
-/

namespace LeanVHDLTest.LanguageTests

/-- Refer to groups as constituents and as attribute prefixes. -/
def groups := r#"entity bench is
end entity;

architecture rtl of bench is
  signal a, b : bit;
  group signals is (signal, signal <>);
  group bundles is (group <>);
  group one : signals (a, a);
  group two : signals (b, a);
  group aggregate_group : bundles (one, two);
  attribute width : integer;
  attribute width of two : group is 2;
begin
  process
  begin
    assert two'width = 2 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- A boxed final class permits zero constituents of that class. -/
private def emptyTail := r#"entity bench is
end entity;

architecture rtl of bench is
  signal a, b : bit;
  group signals is (signal, signal <>);
  group bundles is (group <>);
  group one : signals (a);
  group two : signals (b, a);
  group aggregate_group : bundles (one, two);
begin
  process
  begin
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The first association connects to an input. Neither is an output driver. -/
def linkage := r#"entity leaf is
  port (x : linkage bit);
end entity;

architecture rtl of leaf is
begin
end architecture;

entity bench is
  port (a : in bit; b : linkage bit);
end entity;

architecture rtl of bench is
begin
  u : entity work.leaf port map (x => a);
  v : entity work.leaf port map (b);
  process
  begin
    report "completed";
    wait;
  end process;
end architecture;"#

/-- The same instantiation type is used with two distinct generic entities. -/
private def rebound := r#"entity cell is
  generic (type t);
  port (i, j : in t; o : out t);
end entity;

architecture rtl of cell is
begin
  o <= i;
end architecture;

entity alternate is
  generic (type t);
  port (i, j : in t; o : out t);
end entity;

architecture rtl of alternate is
begin
  o <= j;
end architecture;

entity bench is
end entity;

architecture sim of bench is
  component cell is
    generic (type t);
    port (i, j : in t; o : out t);
  end component;
  signal a : bit := '1';
  signal b, direct, rebound : bit := '0';
begin
  u : cell generic map (bit) port map (a, b, direct);
  v : cell generic map (bit) port map (a, b, rebound);
  process
  begin
    wait for 1 ns;
    assert direct = '1' and rebound = '0' severity failure;
    report "completed";
    wait;
  end process;
end architecture;

configuration selected of bench is
  for sim
    for v : cell
      use entity work.alternate(rtl);
    end for;
  end for;
end configuration;"#

/-- A new analysis of a primary or secondary unit supersedes its earlier
version without making an obsolete process part of the design. -/
def replacement := r#"entity bench is
  constant n : integer := 1;
end entity;

entity Bench is
  constant n : integer := 2;
end entity;

architecture rtl of bench is
begin
  assert false report "obsolete architecture" severity failure;
end architecture;

architecture RTL of bench is
begin
  process
  begin
    assert n = 2 severity failure;
    report "completed";
    wait;
  end process;
end architecture;"#

/-- Paired regression inputs and identifiers for the optional comparison suite. -/
def declarationDesigns : List (String × String) :=
  [("replacement", replacement), ("groups", groups), ("emptyTail", emptyTail),
   ("linkage", linkage), ("rebound", rebound), ("procedurePath", procedurePath),
   ("functionPath", functionPath), ("operatorPrefix", operatorPrefix), ("expandedDefault", expandedDefault),
   ("passiveCall", passiveCall), ("concurrentCall", concurrentCall), ("literalProfiles", literalProfiles),
   ("localUpdates", localUpdates), ("sampleInitial", sampleInitial), ("initialReports", initialReports),
   ("packageInitial", packageInitial), ("initializerCall", initializerCall),
   ("interfaceInitial", interfaceInitial), ("boundControl", boundControl), ("heapInitial", heapInitial),
   ("nestedReceiver", nestedReceiver), ("borrowedReceiver", borrowedReceiver),
   ("protectedInitial", protectedInitial), ("protectedHeap", protectedHeap),
   ("fileInitial", fileInitial), ("privateFile", privateFile),
   ("textInitial", textInitial), ("failedField", failedField),
   ("convertedBit", convertedBit), ("convertedInout", convertedInout),
   ("nullActual", nullActual), ("nullSlice", nullSlice), ("nullFormal", nullFormal)]

/-- Use the configuration itself as the elaboration root for the rebinding test. -/
def top (label : String) : String := if label == "rebound" then "selected" else "bench"

end LeanVHDLTest.LanguageTests
