module

public import LinialCounterexamples.Defs

/-! # Introduction: spanning tree leaves and connected domination

Formalizes the Section 1 identity `L_max(G) = n - γ_c(G)` (`eq:lmax_gc`), the equivalence between
the `l(n, δ)` and `γ_c(G)` formulations of Linial's conjecture (`prop:linial_equiv`), the
asymptotic refutation criterion for block families, and the compared baseline theorems.
-/

@[expose] public section

namespace LinialCounterexamples

/-! ## Basic properties and isomorphism invariance -/

theorem isLeaf_iff_degree_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (v : V) :
    IsLeaf T v ↔ T.degree v = 1 := by
  sorry

theorem leafCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (e : T₁ ≃g T₂) :
    leafCount T₁ = leafCount T₂ := by
  sorry

theorem maxLeaves_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    maxLeaves G₁ = maxLeaves G₂ := by
  sorry

theorem isConnectedDominatingSet_iff_of_iso {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (C : Set V) :
    IsConnectedDominatingSet G₁ C ↔ IsConnectedDominatingSet G₂ (e '' C) := by
  sorry

theorem connectedDomNumber_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    connectedDomNumber G₁ = connectedDomNumber G₂ := by
  sorry

theorem exists_spanning_tree_leafCount_eq_maxLeaves {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = maxLeaves G := by
  sorry

theorem leafCount_le_maxLeaves {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hle : T ≤ G) (hT : T.IsTree) :
    leafCount T ≤ maxLeaves G := by
  sorry

theorem exists_min_connectedDominatingSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = connectedDomNumber G := by
  sorry

theorem connectedDomNumber_le_ncard {V : Type*} [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : IsConnectedDominatingSet G C) :
    connectedDomNumber G ≤ C.ncard := by
  sorry

theorem one_le_connectedDomNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    1 ≤ connectedDomNumber G := by
  sorry

theorem connectedDomNumber_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} :
    connectedDomNumber G ≤ Fintype.card V := by
  sorry

/-! ## Section 1 identity and Linial's conjecture -/

/-- **Section 1 identity** (`eq:lmax_gc`). For every connected finite simple graph `G` on `n ≥ 3`
vertices, `L_max(G) = n - γ_c(G)`. -/
theorem maxLeaves_eq_sub_connectedDomNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hG : G.Connected) :
    maxLeaves G = Fintype.card V - connectedDomNumber G := by
  sorry

open Classical in
/-- `l(n, δ)` is attained as a minimum over connected `n`-vertex graphs of minimum degree `≥ δ`. -/
theorem linialMaxLeaf_le_maxLeaves {V : Type*} [Fintype V] {n δ : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V) (hG : G.Connected)
    (hdeg : δ ≤ G.minDegree) :
    linialMaxLeaf n δ ≤ maxLeaves G := by
  sorry

open Classical in
theorem exists_graph_maxLeaves_eq_linialMaxLeaf {n δ : ℕ} (hδ : δ < n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ δ ≤ G.minDegree ∧ maxLeaves G = linialMaxLeaf n δ := by
  sorry

open Classical in
/-- **Section 1 equivalence** (`prop:linial_equiv`). For `δ ≥ 3`, Linial's conjecture at `δ`
holds iff there exists `c : ℝ` such that `γ_c(G) ≤ (3 / (δ + 1)) * n - c` for every connected
`n`-vertex graph (`n > δ`) of minimum degree at least `δ`. -/
theorem linialConjectureFor_iff_connectedDomNumber (δ : ℕ) (hδ : 3 ≤ δ) :
    LinialConjectureFor δ ↔
      ∃ c : ℝ, ∀ n : ℕ, δ < n → ∀ G : SimpleGraph (Fin n), G.Connected → δ ≤ G.minDegree →
        (connectedDomNumber G : ℝ) ≤ 3 / ((δ : ℝ) + 1) * (n : ℝ) - c := by
  sorry

open Classical in
/-- Quantitative contradiction criterion from Section 1: a family of connected `(L * m)`-vertex
graphs of minimum degree at least `δ` with `γ_c(G) = b * L - 2` (or `≥ b * L - 2`) and
`b / m > 3 / (δ + 1)` occurring for arbitrarily large `L` refutes `LinialConjectureFor δ`. -/
theorem not_linialConjectureFor_of_family {δ b m : ℕ} (hδ : 3 ≤ δ) (hb : 0 < b) (hm : 0 < m)
    (hslope : (b : ℝ) / (m : ℝ) > 3 / ((δ : ℝ) + 1))
    (hfam : ∀ L₀ : ℕ, ∃ L : ℕ, L₀ ≤ L ∧ 1 ≤ L ∧
      ∃ G : SimpleGraph (Fin (L * m)), G.Connected ∧ δ ≤ G.minDegree ∧
        b * L - 2 ≤ connectedDomNumber G) :
    ¬ LinialConjectureFor δ := by
  sorry

/-! ## Concrete baseline values (for Challenge compared theorems) -/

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

end LinialCounterexamples
