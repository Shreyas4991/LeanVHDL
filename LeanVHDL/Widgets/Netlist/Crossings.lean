/-
Copyright (c) 2026 LeanVHDL Contributors.
Authors: LeanVHDL Contributors
SPDX-License-Identifier: GPL-3.0-only
-/

import Std.Data.TreeMap.Slice
import Std.Data.TreeSet.Slice
import Std.Data.HashSet.Basic

/-!
# Wire bridges and junctions in circuit diagrams

A horizontal run arches over an unrelated vertical wire. A branch of
the same net receives a junction dot instead. All consumers of one
output share its vertical track. Combining their spans first keeps
crossings independent of the order in which the connections are drawn.
-/

namespace LeanVHDL.Widgets.Netlist.Crossings

/-- An orthogonal polyline in drawing order, including both terminals. -/
structure Route where
  /-- Electrical identity of the source terminal on this sheet. -/
  net : Nat
  /-- Consecutive points share either their x or their y coordinate. -/
  points : List (Nat × Nat)

/-- A vertical routing track, possibly shared by several branches. -/
private structure Track where
  /-- Net assigned to this x coordinate by the layout. -/
  net : Nat
  /-- Topmost extent of the shared wire. -/
  top : Nat
  /-- Bottommost extent of the shared wire. -/
  bottom : Nat

/-- Index the vertical spans by x so that each horizontal segment only
inspects the tracks between its endpoints. -/
private def tracks (routes : Array Route) : Std.TreeMap Nat Track := Id.run do
  let mut result : Std.TreeMap Nat Track := {}
  for route in routes do
    for (x,a) in route.points, (u,b) in route.points.drop 1 do
      if x != u || a == b then continue
      let old := result.getD x ⟨route.net,a,b⟩
      result := result.insert x ⟨route.net,min old.top (min a b),max old.bottom (max a b)⟩
  return result

/-- Horizontal bridge centers, vertical clearances and shared branch points. -/
private structure Marks where
  /-- Columns crossed at each height, sorted left to right. -/
  jumps : Std.HashMap (Nat × Nat) (Std.TreeSet Nat) := {}
  /-- Heights of the crests to leave clear on each vertical track. -/
  gaps : Std.HashMap Nat (Std.TreeSet Nat) := {}
  /-- Connected branches, deduplicated across all consumers. -/
  dots : Std.HashSet (Nat × Nat) := {}

/-- Intersections must be interior to both runs. A horizontal endpoint
on its own vertical trunk is a junction only if the trunk continues. -/
private def classify (routes : Array Route) : Marks := Id.run do
  let vertical := tracks routes
  let mut marks : Marks := {}
  for route in routes do
    for (a,y) in route.points, (b,v) in route.points.drop 1 do
      if y != v || a == b then continue
      let lo := min a b
      let hi := max a b
      for (x,t) in vertical[lo...=hi].toList do
        unless t.top < y && y < t.bottom do continue
        if t.net == route.net then
          marks := {marks with dots := marks.dots.insert (x,y)}
        else if lo < x && x < hi then
          let row := (marks.jumps.getD (route.net,y) {}).insert x
          let col := (marks.gaps.getD x {}).insert (y - 4)
          marks := {marks with jumps := marks.jumps.insert (route.net,y) row, gaps := marks.gaps.insert x col}
  return marks

/-- Reverse the arc sweep on a returning wire so every bridge bows upward. -/
private def horizontal (marks : Marks) (net a b y : Nat) : String := Id.run do
  let some row := marks.jumps[(net,y)]? | return s!" H{b}"
  let lo := min a b
  let hi := max a b
  let xs := row[lo<...hi].toList
  let mut path := ""
  for x in (if a < b then xs else xs.reverse) do
    path := path ++ if a < b then s!" H{x - 4} A4 4 0 0 1 {x + 4} {y}"
      else s!" H{x + 4} A4 4 0 0 0 {x - 4} {y}"
  return path ++ s!" H{b}"

/-- Interrupt the lower wire under each arc. Explicit gaps remain visible
in either theme, even if the user highlights the underlying wire. -/
private def vertical (marks : Marks) (x a b : Nat) : String := Id.run do
  let some col := marks.gaps[x]? | return s!" V{b}"
  let lo := min a b
  let hi := max a b
  let ys := col[lo<...hi].toList
  let mut path := ""
  for y in (if a < b then ys else ys.reverse) do
    let top := max lo (y - 3)
    let bottom := min hi (y + 3)
    path := path ++ if a < b then s!" V{top} M{x} {bottom}" else s!" V{bottom} M{x} {top}"
  return path ++ s!" V{b}"

/-- Keep one path per edge for hit testing, inspection and fan tracing. -/
private def draw (marks : Marks) (route : Route) : String := Id.run do
  let some (x,y) := route.points.head? | return ""
  let mut path := s!"M{x} {y}"
  for (a,u) in route.points, (b,v) in route.points.drop 1 do
    if a != b then path := path ++ horizontal marks route.net a b u
    else if u != v then path := path ++ vertical marks a u v
  return path

/-- Convert all routes on one sheet to SVG paths and real junction locations. -/
def render (routes : Array Route) : Array String × List (Nat × Nat) :=
  let marks := classify routes
  (routes.map (draw marks), marks.dots.toList)

end LeanVHDL.Widgets.Netlist.Crossings
