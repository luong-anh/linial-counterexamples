module

public import LinialCounterexamples.Structural.MissedSet

/-! # Section 3: The clique-block family

Formalizes the clique-block constructions (`sec:clique`): characterization of `w₀(δ)`,
inequality `(1)` (`eq:strict`), cyclic-interval missed sets for `δ ∈ {12, 16} ∪ [18, ∞)`
(both `w₀` and `w_reg` regular realizations), and the three-portal clique block for `δ = 15`.
-/

@[expose] public section

namespace LinialCounterexamples

/-- Characterization of `w₀(δ)`: for `δ ≥ 9`, `w₀(δ)` is the least integer `w ≥ 4` satisfying
`w * (w - 3) ≥ δ - 2`. -/
theorem w0_eq_sInf {δ : ℕ} (hδ : 9 ≤ δ) :
    w0 δ = sInf { w : ℕ | 4 ≤ w ∧ δ - 2 ≤ w * (w - 3) } := by
  sorry

/-- Equivalence **(1)** (`eq:strict`): `3 * w < δ + 4 ↔ 4 / (δ + w) > 3 / (δ + 1)`. -/
theorem eq3_1_strict {δ w : ℕ} (hδ : 1 ≤ δ) (hw : 1 ≤ w) :
    3 * w < δ + 4 ↔ (4 : ℝ) / ((δ + w : ℕ) : ℝ) > 3 / ((δ : ℝ) + 1) := by
  sorry

theorem clique_params_bounds {δ : ℕ} (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) {w : ℕ}
    (hw : w = w0 δ ∨ w = wReg δ) :
    5 ≤ w ∧ δ - 2 ≤ w * (w - 3) ∧ 3 * w < δ + 4 ∧ w < δ - 2 ∧ w - 3 < δ - 2 := by
  sorry

/-- Cyclic interval missed sets `M_j = { (j(w - 3) + t) mod s : 0 ≤ t < w - 3 }` for `0 ≤ j < w`. -/
def cliqueMissedSets (s w : ℕ) (j : Fin w) : Finset (Fin s) :=
  if hs : 0 < s then
    (Finset.range (w - 3)).image (fun t => ⟨(j.1 * (w - 3) + t) % s, Nat.mod_lt _ hs⟩)
  else
    ∅

theorem cliqueMissedSets_card {s w : ℕ} (hw : 4 ≤ w) (hws : w - 3 < s) (j : Fin w) :
    (cliqueMissedSets s w j).card = w - 3 := by
  sorry

theorem cliqueMissedSets_cover {s w : ℕ} (hw : 4 ≤ w) (hws : w - 3 < s) (hcov : s ≤ w * (w - 3))
    (y : Fin s) :
    ∃ j : Fin w, y ∈ cliqueMissedSets s w j := by
  sorry

theorem cliqueMissedSets_missCount_bounds {s w : ℕ} (hw : 4 ≤ w) (hws : w < s)
    (hcov : s ≤ w * (w - 3)) :
    (∀ y : Fin s, 1 ≤ missCount (cliqueMissedSets s w) y ∧
      missCount (cliqueMissedSets s w) y ≤ w - 3) ∧
    (∀ y₁ y₂ : Fin s, missCount (cliqueMissedSets s w) y₁ ≤
      missCount (cliqueMissedSets s w) y₂ + 1) := by
  sorry

theorem cliqueFamily_parity {δ w : ℕ} (hδ : 12 ≤ δ) (hw : 5 ≤ w) :
    Even ((((δ - 2 : ℕ) : ℤ) * (((δ - 2 : ℕ) : ℤ) - (w : ℤ)) +
      (w : ℤ) * ((w : ℤ) - 3))) ↔ Even (δ * (δ + w)) := by
  sorry

open Classical in
/-- Section 3 clique-block family with `w = w₀(δ)` (minimum degree `δ`, `γ_c = 4L - 2`) for
`δ ∈ {12, 16}` or `δ ≥ 18`, all `L ≥ 2`. -/
theorem cliqueFamily_minDegree {δ : ℕ} (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * (δ + w0 δ))),
      RealizesBlockParams δ 4 (δ + w0 δ) L G := by
  sorry

open Classical in
/-- Section 3 regular clique-block family with `w = w_reg(δ)` (`δ`-regular, `γ_c = 4L - 2`) for
`δ ∈ {12, 16}` or `δ ≥ 18`, all `L ≥ 2`. -/
theorem cliqueFamily_regular {δ : ℕ} (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * (δ + wReg δ))),
      RealizesBlockParams δ 4 (δ + wReg δ) L G ∧ G.IsRegularOfDegree δ := by
  sorry

/-- Missed sets `M_j = {2j, 2j + 1}` for `δ = 15`, `p = 3`, `s = 12`, `w = 6`. -/
def degree15MissedSets (j : Fin 6) : Finset (Fin 12) :=
  {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}

open Classical in
/-- Section 3 regular three-portal clique-block family for `δ = 15` (`m = 21`, `b = 4`, even
`L ≥ 2`). -/
theorem degree15_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 21)),
      RealizesBlockParams 15 4 21 L G ∧ G.IsRegularOfDegree 15 := by
  sorry

end LinialCounterexamples
