module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all LinialCounterexamples.Basic.Combinatorics.SimpleGraph.AlmostRegular
import all LinialCounterexamples.Basic.Combinatorics.SimpleGraph.Multigraph
import all LinialCounterexamples.CliqueFamily
import all LinialCounterexamples.CoveringFamily
import all LinialCounterexamples.Defs
import all LinialCounterexamples.Gadget.Attachment
import all LinialCounterexamples.Gadget.Degree11
import all LinialCounterexamples.Gadget.Degree9
import all LinialCounterexamples.Introduction
import all LinialCounterexamples.Main
import all LinialCounterexamples.Structural.MissedSet
import all LinialCounterexamples.Structural.RootedDomination
import all LinialCounterexamples.Structural.Wiring
import all LinialCounterexamples.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.
-/

open Lean Elab Command

namespace Audit

/-- No external cited results are assumed or proved separately in this original-results
formalization. -/
meta def externalResults : List (String × Name) := []

/-- Results of the manuscript, in manuscript order. -/
meta def paperResults : List (String × Name) :=
  [("Eq (lmax_gc)", ``LinialCounterexamples.maxLeaves_eq_sub_connectedDomNumber),
   ("Prop (linial_equiv)", ``LinialCounterexamples.linialConjectureFor_iff_connectedDomNumber),
   ("Sec 1 criterion", ``LinialCounterexamples.not_linialConjectureFor_of_family),
   ("Thm 1", ``LinialCounterexamples.theorem1),
   ("Thm 1(i)", ``LinialCounterexamples.theorem1_part1),
   ("Thm 1(ii)", ``LinialCounterexamples.theorem1_part2),
   ("Thm 1(iii)", ``LinialCounterexamples.theorem1_part3),
   ("Main refutation", ``LinialCounterexamples.linial_conjecture_fails),
   ("Sec 1 (delta=9 ex.)", ``LinialCounterexamples.delta9_example),
   ("Lemma 2 (wiring)", ``LinialCounterexamples.lemma2_wiring),
   ("Lemma 2 (connected)", ``LinialCounterexamples.wiredGraph_connected),
   ("Lemma 2 (portal deg)", ``LinialCounterexamples.wiredGraph_portal_degree),
   ("Lemma 2 (nonportal deg)", ``LinialCounterexamples.wiredGraph_nonportal_degree),
   ("Lemma 2 (B' conn)", ``LinialCounterexamples.reducedGraph_connected),
   ("Lemma 2 (indep of S)", ``LinialCounterexamples.rootedConnectedDomNumber_indep_of_S),
   ("Lemma 3 (almost-regular)", ``SimpleGraph.exists_degree_eq_of_sub_le_one),
   ("Prop 4(1a)", ``LinialCounterexamples.prop4_missed_minDegree),
   ("Prop 4(1b)", ``LinialCounterexamples.prop4_missed_regular),
   ("Prop 4(2)", ``LinialCounterexamples.prop4_missed_edgeless),
   ("Prop 4(3)", ``LinialCounterexamples.prop4_missed_covering),
   ("Sec 3 (w0 sInf)", ``LinialCounterexamples.w0_eq_sInf),
   ("Eq (1)", ``LinialCounterexamples.eq3_1_strict),
   ("Sec 3 bounds", ``LinialCounterexamples.clique_params_bounds),
   ("Sec 3 (min deg)", ``LinialCounterexamples.cliqueFamily_minDegree),
   ("Sec 3 (regular)", ``LinialCounterexamples.cliqueFamily_regular),
   ("Sec 3 (delta=15)", ``LinialCounterexamples.degree15_regular),
   ("Sec 4 (covering)", ``LinialCounterexamples.coveringFamily_regular),
   ("Table 1 (delta=10)", ``LinialCounterexamples.degree10_regular),
   ("Table 1 (delta=13)", ``LinialCounterexamples.degree13_regular),
   ("Table 1 (delta=14)", ``LinialCounterexamples.degree14_regular),
   ("Table 1 (delta=17)", ``LinialCounterexamples.degree17_regular),
   ("Lemma 5 (attachment)", ``LinialCounterexamples.lemma5_attachment),
   ("Lemma 6 (W_9)", ``LinialCounterexamples.lemma6_gadgetnine),
   ("Sec 5.1 (delta=9)", ``LinialCounterexamples.degree9_regular),
   ("Lemma 7 (W_11)", ``LinialCounterexamples.lemma7_gadget),
   ("Sec 5.2 (delta=11)", ``LinialCounterexamples.degree11_minDegree),
   ("Table 2", ``LinialCounterexamples.table2_bounds),
   ("Sec 6 Remark", ``LinialCounterexamples.remark6_small_degrees)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/LinialCounterexamples/comparator.json`), as restated in `Solution.lean`. -/
meta def solutionResults : List Name :=
  [``LinialCounterexamplesChallenge.theorem1,
   ``LinialCounterexamplesChallenge.theorem1_part1,
   ``LinialCounterexamplesChallenge.theorem1_part2,
   ``LinialCounterexamplesChallenge.theorem1_part3,
   ``LinialCounterexamplesChallenge.linial_conjecture_fails,
   ``LinialCounterexamplesChallenge.connectedDomNumber_completeGraph,
   ``LinialCounterexamplesChallenge.maxLeaves_completeGraph,
   ``LinialCounterexamplesChallenge.connectedDomNumber_cycleGraph,
   ``LinialCounterexamplesChallenge.maxLeaves_cycleGraph,
   ``LinialCounterexamplesChallenge.linialMaxLeaf_four_three,
   ``LinialCounterexamplesChallenge.w0_twelve,
   ``LinialCounterexamplesChallenge.wReg_nineteen,
   ``LinialCounterexamplesChallenge.maxLeaves_eq_sub_connectedDomNumber,
   ``LinialCounterexamplesChallenge.linialConjectureFor_iff_connectedDomNumber]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under `LinialCounterexamples` (excluding
`Challenge`), including `LinialCounterexamples.Solution`. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`LinialCounterexamples).isPrefixOf m && m != `LinialCounterexamples.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
