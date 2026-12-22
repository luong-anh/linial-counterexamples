module

public import Mathlib

/-! # Linial Counterexamples Challenge

Formal statement of record for explicit counterexamples to Linial's many-leaf spanning tree
conjecture for all minimum degrees `δ ≥ 9`.

## Definitions and conventions

* All graphs are finite undirected simple graphs (`SimpleGraph V` on a `Fintype V`).
* `IsLeaf T v` means `v` has a unique neighbor in `T` (equivalent to `T.degree v = 1` for
  finite graphs); `leafCount T` is the number of leaves of `T`.
* `maxLeaves G` (`L_max(G)`) is the supremum of `leafCount T` over all spanning trees
  `T ≤ G` (`T.IsTree`).
* `IsConnectedDominatingSet G C` means `(G.induce C).Connected` (so `C` is nonempty and
  induces a connected subgraph) and every vertex of `G` belongs to `C` or is adjacent to
  some vertex in `C`; `connectedDomNumber G` (`γ_c(G)`) is its minimum cardinality.
* `linialMaxLeaf n δ` (`l(n, δ)`) is the largest integer `m` such that every connected simple
  graph `G` on `Fin n` with `G.minDegree ≥ δ` satisfies `maxLeaves G ≥ m`.
* `LinialConjectureFor δ` asserts the existence of a real constant `c` depending only on `δ`
  such that `l(n, δ) ≥ ((δ - 2) / (δ + 1)) * n + c` for all integers `n > δ`.
* `w0 δ` is `⌈(3 + √(4δ + 1)) / 2⌉`, and `wReg δ` adjusts `w0 δ` by `+1` when `δ(δ + w0 δ)`
  is odd.

## Main statements

* `theorem1`: for every `δ ≥ 9`, existence of positive integers `b, m` with
  `b / m > 3 / (δ + 1)` and `L`-block counterexample families for all `L ≥ 2` (even `L ≥ 2`
  when `δ ∈ {9, 13, 15, 17}`), `δ`-regular whenever `δ ≠ 11`.
* `theorem1_part1`, `theorem1_part2`, `theorem1_part3`: the explicit parameter families
  `(b, m)` and regularity/parity claims for each range of `δ ≥ 9`.
* `linial_conjecture_fails`: Linial's conjecture fails for every `δ ≥ 9`.
* Compared theorems: `connectedDomNumber_completeGraph`, `maxLeaves_completeGraph`,
  `connectedDomNumber_cycleGraph`, `maxLeaves_cycleGraph`, `linialMaxLeaf_four_three`,
  `w0_twelve`, `wReg_nineteen`, `maxLeaves_eq_sub_connectedDomNumber`, and
  `linialConjectureFor_iff_connectedDomNumber`.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace LinialCounterexamples

/-- A vertex `v` is a leaf of a simple graph `T` if it has a unique neighbor in `T`. -/
def IsLeaf {V : Type*} (T : SimpleGraph V) (v : V) : Prop :=
  ∃! w : V, T.Adj v w

open Classical in
/-- The number of leaves of a finite simple graph `T`. -/
noncomputable def leafCount {V : Type*} [Fintype V] (T : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (IsLeaf T)).card

/-- The maximum number of leaves among all spanning trees of a finite simple graph `G`
(`0` if `G` is not connected). -/
noncomputable def maxLeaves {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k }

/-- A vertex subset `C : Set V` is a *connected dominating set* of `G` if the induced subgraph
`G[C]` is connected and every vertex of `G` lies in `C` or has a neighbor in `C`. -/
def IsConnectedDominatingSet {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  (G.induce C).Connected ∧ ∀ v : V, v ∈ C ∨ ∃ u ∈ C, G.Adj u v

/-- The connected domination number `γ_c(G)` of a finite simple graph `G`, i.e., the minimum
cardinality of a connected dominating set (`0` if `G` is not connected). -/
noncomputable def connectedDomNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = k }

open Classical in
/-- For integers `n > δ ≥ 3`, `l(n, δ)` (`linialMaxLeaf n δ`) is the largest integer `m` such
that every connected `n`-vertex simple graph of minimum degree at least `δ` has a spanning tree
with at least `m` leaves. -/
noncomputable def linialMaxLeaf (n δ : ℕ) : ℕ :=
  sSup { m : ℕ | ∀ G : SimpleGraph (Fin n), G.Connected → δ ≤ G.minDegree → m ≤ maxLeaves G }

/-- Linial's conjecture at minimum degree `δ`: there is a real constant `c` such that
`l(n, δ) ≥ ((δ - 2) / (δ + 1)) * n + c` for all integers `n > δ`. -/
def LinialConjectureFor (δ : ℕ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, δ < n →
    ((δ : ℝ) - 2) / ((δ : ℝ) + 1) * (n : ℝ) + c ≤ (linialMaxLeaf n δ : ℝ)

/-- The clique-block parameter `w₀(δ) = ⌈(3 + √(4δ + 1)) / 2⌉`. -/
noncomputable def w0 (δ : ℕ) : ℕ :=
  Nat.ceil ((3 + Real.sqrt (4 * (δ : ℝ) + 1)) / 2)

/-- The regular clique-block parameter `w_reg(δ)`: `w₀(δ)` if `δ(δ + w₀(δ))` is even, and
`w₀(δ) + 1` otherwise. -/
noncomputable def wReg (δ : ℕ) : ℕ :=
  if Even (δ * (δ + w0 δ)) then w0 δ else w0 δ + 1

open Classical in
/-- A graph `G` on `L * m` vertices realizes the block parameters `(δ, b, m)` at `L` blocks if
`G` is connected, has minimum degree exactly `δ`, connected domination number `b * L - 2`, and
maximum leaf count `(1 - b / m) * (L * m) + 2`. -/
def RealizesBlockParams (δ b m L : ℕ) (G : SimpleGraph (Fin (L * m))) : Prop :=
  G.Connected ∧
  G.minDegree = δ ∧
  connectedDomNumber G = b * L - 2 ∧
  (maxLeaves G : ℝ) = (1 - (b : ℝ) / (m : ℝ)) * ((L * m : ℕ) : ℝ) + 2

end LinialCounterexamples
-- END SHARED DEFINITIONS

namespace LinialCounterexamplesChallenge

open LinialCounterexamples

/-! ## Compared theorems -/

theorem connectedDomNumber_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    connectedDomNumber (SimpleGraph.completeGraph (Fin n)) = 1 := by
  sorry

theorem maxLeaves_completeGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.completeGraph (Fin n)) = n - 1 := by
  sorry

theorem connectedDomNumber_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    connectedDomNumber (SimpleGraph.cycleGraph n) = n - 2 := by
  sorry

theorem maxLeaves_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.cycleGraph n) = 2 := by
  sorry

theorem linialMaxLeaf_four_three : linialMaxLeaf 4 3 = 3 := by
  sorry

theorem w0_twelve : w0 12 = 5 := by
  sorry

theorem wReg_nineteen : wReg 19 = 7 := by
  sorry

theorem maxLeaves_eq_sub_connectedDomNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hG : G.Connected) :
    maxLeaves G = Fintype.card V - connectedDomNumber G := by
  sorry

open Classical in
theorem linialConjectureFor_iff_connectedDomNumber (δ : ℕ) (hδ : 3 ≤ δ) :
    LinialConjectureFor δ ↔
      ∃ c : ℝ, ∀ n : ℕ, δ < n → ∀ G : SimpleGraph (Fin n), G.Connected → δ ≤ G.minDegree →
        (connectedDomNumber G : ℝ) ≤ 3 / ((δ : ℝ) + 1) * (n : ℝ) - c := by
  sorry

/-! ## Main results -/

open Classical in
/-- **Theorem 1** (`thm:main`). For every integer `δ ≥ 9`, there exist positive integers `b, m`
with `b / m > 3 / (δ + 1)` and connected simple graphs `G` on `L * m` vertices of minimum degree
`δ` satisfying `γ_c(G) = b * L - 2` and `L_max(G) = (1 - b / m) * (L * m) + 2` for all `L ≥ 2`
(all even `L ≥ 2` when `δ ∈ {9, 13, 15, 17}`), with `δ`-regular realizations when `δ ≠ 11`. -/
theorem theorem1 (δ : ℕ) (hδ : 9 ≤ δ) :
    ∃ b m : ℕ, 0 < b ∧ 0 < m ∧ (b : ℝ) / (m : ℝ) > 3 / ((δ : ℝ) + 1) ∧
      ∀ L : ℕ, 2 ≤ L → (δ = 9 ∨ δ = 13 ∨ δ = 15 ∨ δ = 17 → Even L) →
        ∃ G : SimpleGraph (Fin (L * m)),
          RealizesBlockParams δ b m L G ∧
          (δ ≠ 11 → G.IsRegularOfDegree δ) := by
  sorry

open Classical in
/-- **Theorem 1(i)** (`thm:main`). Explicit clique-block parameters `(4, δ + w₀(δ))` and regular
parameters `(4, δ + w_reg(δ))` for `δ ∈ {12, 16}` or `δ ≥ 18`, existing for all `L ≥ 2`. -/
theorem theorem1_part1 (δ : ℕ) (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) :
    ((4 : ℝ) / ((δ + w0 δ : ℕ) : ℝ) > 3 / ((δ : ℝ) + 1) ∧
      ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * (δ + w0 δ))),
        RealizesBlockParams δ 4 (δ + w0 δ) L G) ∧
    ((4 : ℝ) / ((δ + wReg δ : ℕ) : ℝ) > 3 / ((δ : ℝ) + 1) ∧
      ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * (δ + wReg δ))),
        RealizesBlockParams δ 4 (δ + wReg δ) L G ∧ G.IsRegularOfDegree δ) := by
  sorry

open Classical in
/-- **Theorem 1(ii)** (`thm:main`). Explicit regular parameters for `δ ∈ {10, 13, 14, 15, 17}`. -/
theorem theorem1_part2 :
    ((5 : ℝ) / 18 > 3 / 11 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 18)),
      RealizesBlockParams 10 5 18 L G ∧ G.IsRegularOfDegree 10) ∧
    ((5 : ℝ) / 23 > 3 / 14 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 13 5 23 L G ∧ G.IsRegularOfDegree 13) ∧
    ((5 : ℝ) / 24 > 3 / 15 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 24)),
      RealizesBlockParams 14 5 24 L G ∧ G.IsRegularOfDegree 14) ∧
    ((4 : ℝ) / 21 > 3 / 16 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 21)),
      RealizesBlockParams 15 4 21 L G ∧ G.IsRegularOfDegree 15) ∧
    ((5 : ℝ) / 29 > 3 / 18 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 29)),
      RealizesBlockParams 17 5 29 L G ∧ G.IsRegularOfDegree 17) := by
  sorry

open Classical in
/-- **Theorem 1(iii)** (`thm:main`). Explicit parameters for `δ = 9` (9-regular, even `L ≥ 2`)
and `δ = 11` (minimum degree 11, all `L ≥ 2`). -/
theorem theorem1_part3 :
    ((7 : ℝ) / 23 > 3 / 10 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 9 7 23 L G ∧ G.IsRegularOfDegree 9) ∧
    ((8 : ℝ) / 31 > 3 / 12 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 31)),
      RealizesBlockParams 11 8 31 L G) := by
  sorry

/-- Refutation of Linial's conjecture for all minimum degrees `δ ≥ 9`. -/
theorem linial_conjecture_fails (δ : ℕ) (hδ : 9 ≤ δ) : ¬ LinialConjectureFor δ := by
  sorry

end LinialCounterexamplesChallenge
