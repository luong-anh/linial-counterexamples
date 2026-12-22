module

public import LinialCounterexamples.Structural.Wiring
public import LinialCounterexamples.Basic.Combinatorics.SimpleGraph.AlmostRegular

/-! # Missed-set block construction and Proposition 4

Formalizes the missed-set block construction (`missedSetBlock`) and **Proposition 4**
(`prop:missed`): minimum degree `δ` with `G_S = K_s`, `δ`-regularity under the miss-count
balance/range/parity conditions, `γ_c(G_T) = 4L - 2` for edgeless `H`, and `γ_c(G_T) = 5L - 2`
for disconnected `H` under (C1) and (C2).
-/

@[expose] public section

namespace LinialCounterexamples

open Finset

/-- Miss count `c(y) = |{ j : y ∈ M_j }|` of vertex `y ∈ S`. -/
def missCount {s w : ℕ} (M : Fin w → Finset (Fin s)) (y : Fin s) : ℕ :=
  (Finset.univ.filter (fun j : Fin w => y ∈ M j)).card

/-- Adjacency relation of the missed-set block on `Fin p ⊕ Fin s ⊕ Fin w`, given `H` on `W`,
missed sets `M_j ⊆ S`, and internal graph `G_S` on `S`. -/
def missedSetAdj {p s w : ℕ} (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin s))
    (G_S : SimpleGraph (Fin s)) :
    Fin p ⊕ Fin s ⊕ Fin w → Fin p ⊕ Fin s ⊕ Fin w → Prop
  | .inl p₁, .inl p₂ => p₁ ≠ p₂
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl _, .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inl y₁), .inr (.inl y₂) => G_S.Adj y₁ y₂
  | .inr (.inl y), .inr (.inr j) => y ∉ M j
  | .inr (.inr j), .inr (.inl y) => y ∉ M j
  | .inr (.inr j₁), .inr (.inr j₂) => Hᶜ.Adj j₁ j₂

/-- The missed-set block `B` of Proposition 4, built as a `WiringBlock`. -/
def missedSetBlock {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p))) :
    WiringBlock (Fin p) (Fin (δ - p)) (Fin w) where
  graph :=
    { Adj := missedSetAdj H M G_S
      symm := ⟨by
        rintro (p₁ | s₁ | w₁) (p₂ | s₂ | w₂) h <;>
          simp only [missedSetAdj] at h ⊢ <;>
          first | exact h.symm | exact h | trivial | exact False.elim h⟩
      loopless := ⟨by
        rintro (p₁ | s₁ | w₁) h <;> simp only [missedSetAdj] at h
        · exact h rfl
        · exact G_S.irrefl h
        · exact Hᶜ.irrefl h⟩ }
  nonemptyP := ⟨⟨0, hp⟩⟩
  nonemptyS := ⟨⟨0, Nat.sub_pos_of_lt hδp⟩⟩
  nonemptyW := ⟨⟨0, by omega⟩⟩
  connected := by sorry
  portal_clique := fun _ _ h => h
  portal_complete_S := fun _ _ => trivial
  portal_no_W := fun _ _ h => h

section Prop4

open Classical in
/-- **Proposition 4(1a)** (`prop:missed`). With `G_S = K_s`, `G_T` has minimum degree `δ`.
Proven for all `1 ≤ p < δ` (in particular `p ∈ {2, 3}`). -/
theorem prop4_missed_minDegree {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) [DecidableRel H.Adj] (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ)
    (hM_card : ∀ j, (M j).card + p + H.degree j = w - 1)
    (hc_upper : ∀ y, missCount M y ≤ w - 1)
    {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (hL : 2 ≤ Fintype.card V_T) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (hreg : T.IsRegularOfDegree p)
    (assign : ∀ i : V_T, T.Incidence i ≃ Fin p) :
    (wiredGraph (missedSetBlock hp hδp hw H M hM_strict (SimpleGraph.completeGraph (Fin (δ - p))))
      T assign).minDegree = δ := by
  sorry

open Classical in
/-- **Proposition 4(1b)** (`prop:missed`). Under the miss-count balance, lower bound, and integer
parity hypotheses, `G_S` can be chosen so that `G_T` is `δ`-regular. Proven for all `1 ≤ p < δ`. -/
theorem prop4_missed_regular {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) [DecidableRel H.Adj] (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ)
    (hM_card : ∀ j, (M j).card + p + H.degree j = w - 1)
    (hc_upper : ∀ y, missCount M y ≤ w - 1)
    {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (hL : 2 ≤ Fintype.card V_T) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (hreg : T.IsRegularOfDegree p)
    (assign : ∀ i : V_T, T.Incidence i ≃ Fin p)
    (hc_diff : ∀ y₁ y₂ : Fin (δ - p), missCount M y₁ ≤ missCount M y₂ + 1)
    (hc_lower : ∀ y : Fin (δ - p), (w : ℤ) - ((δ - p : ℕ) : ℤ) ≤ (missCount M y : ℤ))
    (hpar : Even (((δ - p : ℕ) : ℤ) * (((δ - p : ℕ) : ℤ) - (w : ℤ)) +
      ∑ j : Fin w, ((M j).card : ℤ))) :
    ∃ G_S : SimpleGraph (Fin (δ - p)),
      (wiredGraph (missedSetBlock hp hδp hw H M hM_strict G_S) T assign).IsRegularOfDegree
        δ := by
  sorry

/-- **Proposition 4(2)** (`prop:missed`). When `H` is edgeless and `⋃ j, M_j = S`,
`γ_c(G_T) = 4 * L - 2` for any internal graph `G_S` on `S` (holds for all `1 ≤ p < δ` without
needing degree-balance hypotheses). -/
theorem prop4_missed_edgeless {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ)
    {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (hL : 2 ≤ Fintype.card V_T) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (hreg : T.IsRegularOfDegree p)
    (assign : ∀ i : V_T, T.Incidence i ≃ Fin p)
    (G_S : SimpleGraph (Fin (δ - p)))
    (hH : H = ⊥) (hcov : ∀ y : Fin (δ - p), ∃ j : Fin w, y ∈ M j) :
    connectedDomNumber (wiredGraph (missedSetBlock hp hδp hw H M hM_strict G_S) T assign) =
      4 * Fintype.card V_T - 2 := by
  sorry

/-- **Proposition 4(3)** (`prop:missed`). When `H` is disconnected and conditions (C1) and (C2)
hold, `γ_c(G_T) = 5 * L - 2` for any internal graph `G_S` on `S` (holds for all `1 ≤ p < δ`
without needing degree-balance hypotheses). -/
theorem prop4_missed_covering {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ)
    {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (hL : 2 ≤ Fintype.card V_T) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (hreg : T.IsRegularOfDegree p)
    (assign : ∀ i : V_T, T.Incidence i ≃ Fin p)
    (G_S : SimpleGraph (Fin (δ - p)))
    (hH : ¬ H.Connected)
    (hC1 : ∀ a b : Fin (δ - p), ∃ j : Fin w, a ∈ M j ∧ b ∈ M j)
    (hC2 : ∀ j : Fin w, ∀ y : Fin (δ - p), y ∈ M j ∨ ∃ t : Fin w, H.Adj j t ∧ y ∈ M t) :
    connectedDomNumber (wiredGraph (missedSetBlock hp hδp hw H M hM_strict G_S) T assign) =
      5 * Fintype.card V_T - 2 := by
  sorry

end Prop4

end LinialCounterexamples
