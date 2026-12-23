module

public import LinialCounterexamples.Main

/-! # Linial Counterexamples Solution

Restates every theorem of `LinialCounterexamples.Challenge` in `LinialCounterexamplesChallenge`
and proves it from `LinialCounterexamples.Main`.
-/

@[expose] public section

namespace LinialCounterexamplesChallenge

open LinialCounterexamples

/-! ## Compared theorems -/

theorem connectedDomNumber_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    connectedDomNumber (SimpleGraph.completeGraph (Fin n)) = 1 := by
  exact LinialCounterexamples.connectedDomNumber_completeGraph n hn

theorem maxLeaves_completeGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.completeGraph (Fin n)) = n - 1 := by
  exact LinialCounterexamples.maxLeaves_completeGraph n hn

theorem connectedDomNumber_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    connectedDomNumber (SimpleGraph.cycleGraph n) = n - 2 := by
  exact LinialCounterexamples.connectedDomNumber_cycleGraph n hn

theorem maxLeaves_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.cycleGraph n) = 2 := by
  exact LinialCounterexamples.maxLeaves_cycleGraph n hn

theorem linialMaxLeaf_four_three : linialMaxLeaf 4 3 = 3 := by
  exact LinialCounterexamples.linialMaxLeaf_four_three

theorem w0_twelve : w0 12 = 5 := by
  exact LinialCounterexamples.w0_twelve

theorem wReg_nineteen : wReg 19 = 7 := by
  exact LinialCounterexamples.wReg_nineteen

theorem maxLeaves_eq_sub_connectedDomNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hG : G.Connected) :
    maxLeaves G = Fintype.card V - connectedDomNumber G := by
  exact LinialCounterexamples.maxLeaves_eq_sub_connectedDomNumber G hn hG

open Classical in
theorem linialConjectureFor_iff_connectedDomNumber (δ : ℕ) (hδ : 3 ≤ δ) :
    LinialConjectureFor δ ↔
      ∃ c : ℝ, ∀ n : ℕ, δ < n → ∀ G : SimpleGraph (Fin n), G.Connected → δ ≤ G.minDegree →
        (connectedDomNumber G : ℝ) ≤ 3 / ((δ : ℝ) + 1) * (n : ℝ) - c := by
  exact LinialCounterexamples.linialConjectureFor_iff_connectedDomNumber δ hδ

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
  exact LinialCounterexamples.theorem1 δ hδ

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
  exact LinialCounterexamples.theorem1_part1 δ hδ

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
  exact LinialCounterexamples.theorem1_part2

open Classical in
/-- **Theorem 1(iii)** (`thm:main`). Explicit parameters for `δ = 9` (9-regular, even `L ≥ 2`)
and `δ = 11` (minimum degree 11, all `L ≥ 2`). -/
theorem theorem1_part3 :
    ((7 : ℝ) / 23 > 3 / 10 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 9 7 23 L G ∧ G.IsRegularOfDegree 9) ∧
    ((8 : ℝ) / 31 > 3 / 12 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 31)),
      RealizesBlockParams 11 8 31 L G) := by
  exact LinialCounterexamples.theorem1_part3

/-- Refutation of Linial's conjecture for all minimum degrees `δ ≥ 9`. -/
theorem linial_conjecture_fails (δ : ℕ) (hδ : 9 ≤ δ) : ¬ LinialConjectureFor δ := by
  exact LinialCounterexamples.linial_conjecture_fails δ hδ

end LinialCounterexamplesChallenge
