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

def missedSetGraph {p s w : ℕ} (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin s))
    (G_S : SimpleGraph (Fin s)) : SimpleGraph (Fin p ⊕ Fin s ⊕ Fin w) where
  Adj := missedSetAdj H M G_S
  symm := ⟨by
    rintro (p₁ | s₁ | w₁) (p₂ | s₂ | w₂) h <;>
      simp only [missedSetAdj] at h ⊢ <;> first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (p₁ | s₁ | w₁) h <;> simp only [missedSetAdj] at h
    · exact h rfl
    · exact G_S.irrefl h
    · exact Hᶜ.irrefl h⟩

/-- The missed-set block `B` of Proposition 4, built as a `WiringBlock`. -/
def missedSetBlock {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p))) :
    WiringBlock (Fin p) (Fin (δ - p)) (Fin w) where
  graph := missedSetGraph H M G_S
  nonemptyP := ⟨⟨0, hp⟩⟩
  nonemptyS := ⟨⟨0, Nat.sub_pos_of_lt hδp⟩⟩
  nonemptyW := ⟨⟨0, by omega⟩⟩
  connected := by
    let G₀ := missedSetGraph (p := p) H M G_S
    have : Nonempty (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := ⟨.inl ⟨0, hp⟩⟩
    let q₀ : Fin p := ⟨0, hp⟩
    have hreach : ∀ z : Fin p ⊕ Fin (δ - p) ⊕ Fin w, G₀.Reachable (.inl q₀) z := by
      rintro (x | y | j)
      · exact if h : q₀ = x then h ▸ .refl _ else SimpleGraph.Adj.reachable (G := G₀) h
      · exact SimpleGraph.Adj.reachable (G := G₀) trivial
      · obtain ⟨y, _, hy⟩ := Finset.exists_of_ssubset (hM_strict j)
        exact (show G₀.Adj (.inl q₀) (.inr (.inl y)) from trivial).reachable.trans
          (show G₀.Adj (.inr (.inl y)) (.inr (.inr j)) from hy).reachable
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  portal_clique := fun _ _ h => h
  portal_complete_S := fun _ _ => trivial
  portal_no_W := fun _ _ h => h

section Prop4

open Classical in
private lemma missedSetBlock_S_degree {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p)))
    (y : Fin (δ - p)) :
    (missedSetBlock hp hδp hw H M hM_strict G_S).graph.degree (.inr (.inl y)) =
      p + (w - missCount M y) + G_S.degree y := by
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let N_P : Finset (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := Finset.univ.image Sum.inl
  let N_S : Finset (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := (G_S.neighborFinset y).image (Sum.inr ∘ Sum.inl)
  let T_miss : Finset (Fin w) := Finset.univ.filter fun j : Fin w => y ∉ M j
  let N_W : Finset (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := T_miss.image (Sum.inr ∘ Sum.inr)
  have hnf : B.graph.neighborFinset (.inr (.inl y)) = N_P ∪ (N_W ∪ N_S) := by
    ext (x | y' | j) <;>
      (rw [SimpleGraph.mem_neighborFinset]
       simp [B, missedSetBlock, missedSetGraph, missedSetAdj, N_P, N_W, N_S, T_miss])
  have hdPW : Disjoint N_P (N_W ∪ N_S) := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [N_P, N_W, N_S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, rfl⟩ := h1; rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hdWS : Disjoint N_W N_S := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [N_W, N_S, Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
  have hmiss : T_miss.card = w - missCount M y := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w)))
      (p := fun j => y ∈ M j)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change missCount M y + T_miss.card = w at hsum; omega
  rw [← B.graph.card_neighborFinset_eq_degree, hnf,
    Finset.card_union_of_disjoint hdPW, Finset.card_union_of_disjoint hdWS,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective),
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
    Finset.card_univ, Fintype.card_fin, hmiss, G_S.card_neighborFinset_eq_degree, ← add_assoc]

open Classical in
private lemma missedSetBlock_W_degree {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) [DecidableRel H.Adj] (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p)))
    (j : Fin w) :
    (missedSetBlock hp hδp hw H M hM_strict G_S).graph.degree (.inr (.inr j)) =
      (δ - p - (M j).card) + (w - 1 - H.degree j) := by
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let N_S : Finset (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := ((M j)ᶜ : Finset _).image (Sum.inr ∘ Sum.inl)
  let N_W : Finset (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := (Hᶜ.neighborFinset j).image (Sum.inr ∘ Sum.inr)
  have hnf : B.graph.neighborFinset (.inr (.inr j)) = N_S ∪ N_W := by
    ext (x | y | j') <;>
      (rw [SimpleGraph.mem_neighborFinset]
       simp [B, missedSetBlock, missedSetGraph, missedSetAdj, N_S, N_W])
  have hdisj : Disjoint N_S N_W := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [N_S, N_W, Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
  rw [← B.graph.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective),
    Finset.card_compl, Fintype.card_fin, Hᶜ.card_neighborFinset_eq_degree, H.degree_compl,
    Fintype.card_fin]

private lemma exists_adj_of_walk_ne {V : Type*} {G : SimpleGraph V} {D : Set V}
    {a b : D} (w : (G.induce D).Walk a b) (hne : a.1 ≠ b.1) :
    ∃ v ∈ D, G.Adj a.1 v := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ v _ hadj _ => exact ⟨v.1, v.2, hadj⟩

private lemma ncard_le_two_imp_subset_pair {α : Type*} [Finite α] {D : Set α} {a b : α}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hcard : D.ncard ≤ 2) :
    ∀ x ∈ D, x = a ∨ x = b := fun x hx => by
  by_contra! hne
  have hsub : ({a, b, x} : Set α) ⊆ D := by rintro z (rfl | rfl | rfl) <;> assumption
  have h3 : ({a, b, x} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hne.1.symm]),
      Set.ncard_insert_of_notMem (by simp [hne.2.symm]), Set.ncard_singleton]
  have := Set.ncard_le_ncard hsub (Set.toFinite D); omega

private lemma missedSetBlock_reduced_three_le_ncard {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ)
    (hw : 2 ≤ w) (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p)))
    (hcov : ∀ y : Fin (δ - p), ∃ j : Fin w, y ∈ M j)
    {D : Set (WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) ⟨0, hp⟩)}
    (hD : IsConnectedDominatingSet
      ((missedSetBlock hp hδp hw H M hM_strict G_S).reducedGraph ⟨0, hp⟩) D)
    (hq' : WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) (Fin w) ⟨0, hp⟩ ∈ D) :
    3 ≤ D.ncard := by
  let q₀ : Fin p := ⟨0, hp⟩
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let q' := WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) (Fin w) q₀
  let mkW : Fin w → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
    fun j => ⟨.inr (.inr j), trivial⟩
  by_contra! hlt
  let j₀ : Fin w := ⟨0, by omega⟩
  obtain ⟨u, huD, hu_ne⟩ : ∃ u ∈ D, u ≠ q' := by
    rcases hD.2 (mkW j₀) with hj₀D | ⟨u, huD, hadj⟩
    · exact ⟨mkW j₀, hj₀D, fun h => by cases congrArg Subtype.val h⟩
    · exact ⟨u, huD, fun h => B.portal_no_W q₀ j₀ ((show u.1 = .inl q₀ from congrArg Subtype.val h) ▸ hadj)⟩
  have hsub := ncard_le_two_imp_subset_pair hq' huD (Ne.symm hu_ne) (by omega)
  rcases u with ⟨x | (z | j), hu_prop⟩
  · have hxq : x = q₀ := by simpa [WiringBlock.reducedVerts] using hu_prop
    exact hu_ne (Subtype.ext (congrArg Sum.inl hxq))
  · obtain ⟨j, hj⟩ := hcov z
    rcases hD.2 (mkW j) with hjD | ⟨v, hvD, hadj⟩
    · rcases hsub (mkW j) hjD with h | h <;> cases congrArg Subtype.val h
    · rcases hsub v hvD with rfl | rfl
      · exact B.portal_no_W q₀ j hadj
      · exact hadj hj
  · obtain ⟨v, hvD, hadj⟩ := exists_adj_of_walk_ne
      (hD.1 ⟨q', hq'⟩ ⟨⟨.inr (.inr j), hu_prop⟩, huD⟩).some (Ne.symm hu_ne)
    rcases hsub v hvD with rfl | rfl
    · exact (B.reducedGraph q₀).irrefl hadj
    · exact B.portal_no_W q₀ j hadj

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
  have _ := hL
  let G_S := SimpleGraph.completeGraph (Fin (δ - p))
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let G := wiredGraph B T assign
  have hreg' : T.IsRegularOfDegree (Fintype.card (Fin p)) := by simpa using hreg
  have hdeg_portal (i : V_T) (x : Fin p) : G.degree (i, .inl x) = δ := by
    rw [wiredGraph_portal_degree B hreg' assign i x, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨i₀⟩ := hT.nonempty
  have : Nonempty (V_T × (Fin p ⊕ Fin (δ - p) ⊕ Fin w)) := ⟨(i₀, .inl ⟨0, hp⟩)⟩
  refine le_antisymm
    ((G.minDegree_le_degree (i₀, .inl ⟨0, hp⟩)).trans_eq (hdeg_portal i₀ ⟨0, hp⟩))
    (SimpleGraph.le_minDegree_of_forall_le_degree G δ ?_)
  rintro ⟨i, x | y | j⟩
  · exact (hdeg_portal i x).ge
  · rw [wiredGraph_nonportal_degree B assign i (.inl y),
      missedSetBlock_S_degree hp hδp hw H M hM_strict G_S y]
    have hK : G_S.degree y = δ - p - 1 := by
      rw [← SimpleGraph.ncard_neighborSet]
      have h := SimpleGraph.complete_graph_degree (V := Fin (δ - p)) y
      rw [Fintype.card_fin, ← SimpleGraph.ncard_neighborSet] at h
      exact h
    have := hc_upper y; rw [← SimpleGraph.ncard_neighborSet] at hK ⊢; rw [hK]; omega
  · rw [wiredGraph_nonportal_degree B assign i (.inr j),
      missedSetBlock_W_degree hp hδp hw H M hM_strict G_S j]
    have : (M j).card ≤ δ - p := by simpa using Finset.card_le_univ (M j)
    have := hM_card j; omega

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
  have _ := hL; have _ := hT
  let d : Fin (δ - p) → ℕ :=
    fun y => Int.toNat (((δ - p : ℕ) : ℤ) - (w : ℤ) + (missCount M y : ℤ))
  have hd_int (y : Fin (δ - p)) :
      ((d y : ℕ) : ℤ) = ((δ - p : ℕ) : ℤ) - (w : ℤ) + (missCount M y : ℤ) :=
    Int.toNat_of_nonneg (by have := hc_lower y; omega)
  have hdouble : ∑ y : Fin (δ - p), missCount M y = ∑ j : Fin w, (M j).card := by
    simp only [missCount, Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.card_filter]; congr 1; ext y; simp
  have hsum_int : ((∑ y : Fin (δ - p), d y : ℕ) : ℤ) =
      ((δ - p : ℕ) : ℤ) * (((δ - p : ℕ) : ℤ) - (w : ℤ)) + ∑ j : Fin w, ((M j).card : ℤ) := by
    rw [Nat.cast_sum]; simp_rw [hd_int]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Nat.cast_sum, hdouble, Nat.cast_sum]
  have heven : Even (∑ y : Fin (δ - p), d y) := by
    obtain ⟨k, hk⟩ := hsum_int ▸ hpar
    have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    exact ⟨k.toNat, Int.ofNat.inj (by
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, hk_nat]; exact hk)⟩
  obtain ⟨G_S, hG_S⟩ := SimpleGraph.exists_degree_eq_of_sub_le_one (by omega : 1 ≤ δ - p) d
    (fun y => by have := hd_int y; have := hc_upper y; omega)
    (fun y₁ y₂ => by have := hd_int y₁; have := hd_int y₂; have := hc_diff y₁ y₂; omega)
    heven
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  have hreg' : T.IsRegularOfDegree (Fintype.card (Fin p)) := by simpa using hreg
  refine ⟨G_S, ?_⟩
  rintro ⟨i, x | y | j⟩
  · rw [wiredGraph_portal_degree B hreg' assign i x, Fintype.card_fin, Fintype.card_fin]; omega
  · rw [wiredGraph_nonportal_degree B assign i (.inl y),
      missedSetBlock_S_degree hp hδp hw H M hM_strict G_S y, hG_S y]
    have := hd_int y; have := hc_upper y; omega
  · rw [wiredGraph_nonportal_degree B assign i (.inr j),
      missedSetBlock_W_degree hp hδp hw H M hM_strict G_S j]
    have : (M j).card ≤ δ - p := by simpa using Finset.card_le_univ (M j)
    have := hM_card j; omega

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
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let q₀ : Fin p := ⟨0, hp⟩
  let B' := B.reducedGraph q₀
  let q' := WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) (Fin w) q₀
  have hrcd : rootedConnectedDomNumber B' q' = 3 := by
    refine le_antisymm ?_ ?_
    · let j₀ : Fin w := ⟨0, by omega⟩
      obtain ⟨z₀, _, hz₀⟩ := Finset.exists_of_ssubset (hM_strict j₀)
      let mkS : Fin (δ - p) → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
        fun y => ⟨.inr (.inl y), trivial⟩
      let mkW : Fin w → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
        fun j => ⟨.inr (.inr j), trivial⟩
      let D : Set _ := insert q' (insert (mkS z₀) {mkW j₀})
      have hq'_mem : q' ∈ D := Set.mem_insert _ _
      have hz₀_mem : mkS z₀ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hj₀_mem : mkW j₀ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      have hD_conn : (B'.induce D).Connected := by
        have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
        have hreach : ∀ d : D, (B'.induce D).Reachable d ⟨mkS z₀, hz₀_mem⟩ := by
          rintro ⟨_, rfl | rfl | rfl⟩
          · exact (show (B'.induce D).Adj ⟨q', hq'_mem⟩ ⟨mkS z₀, hz₀_mem⟩ from trivial).reachable
          · exact .refl _
          · exact (show (B'.induce D).Adj ⟨mkW j₀, hj₀_mem⟩ ⟨mkS z₀, hz₀_mem⟩ from hz₀).reachable
        exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
      have hD_dom : ∀ v : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀,
          v ∈ D ∨ ∃ u ∈ D, B'.Adj u v := by
        rintro ⟨x | _ | j, hv⟩
        · exact Or.inl ((Subtype.ext (congrArg Sum.inl (show x = q₀ from hv)) :
            (⟨.inl x, hv⟩ : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀) = q') ▸ hq'_mem)
        · exact Or.inr ⟨q', hq'_mem, trivial⟩
        · exact if hj : j = j₀ then Or.inl (hj ▸ hj₀_mem)
            else Or.inr ⟨mkW j₀, hj₀_mem, ⟨Ne.symm hj, by simp [hH]⟩⟩
      have hD_card : D.ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans_eq (by rw [Set.ncard_singleton])) 1)
      exact (rootedConnectedDomNumber_le_ncard ⟨hD_conn, hD_dom⟩ hq'_mem).trans hD_card
    · obtain ⟨D, hD, hq'_mem, hcard⟩ := exists_min_rooted_cds (reducedGraph_connected B q₀) q'
      exact hcard ▸ missedSetBlock_reduced_three_le_ncard hp hδp hw H M hM_strict G_S hcov hD hq'_mem
  rw [lemma2_wiring hL B hT (by simpa using hreg) assign q₀, hrcd]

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
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let q₀ : Fin p := ⟨0, hp⟩
  let B' := B.reducedGraph q₀
  let q' := WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) (Fin w) q₀
  let mkS : Fin (δ - p) → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
    fun y => ⟨.inr (.inl y), trivial⟩
  let mkW : Fin w → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
    fun j => ⟨.inr (.inr j), trivial⟩
  have hrcd : rootedConnectedDomNumber B' q' = 4 := by
    refine le_antisymm ?_ ?_
    · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
      obtain ⟨j₁, j₂, hnreach⟩ : ∃ j₁ j₂ : Fin w, ¬ H.Reachable j₁ j₂ := by
        by_contra! h; exact hH ⟨h⟩
      have hj₁₂_compl : Hᶜ.Adj j₁ j₂ :=
        ⟨fun h => hnreach (h ▸ .refl _), fun hadj => hnreach hadj.reachable⟩
      obtain ⟨z₁, _, hz₁⟩ := Finset.exists_of_ssubset (hM_strict j₁)
      let D : Set _ := insert q' (insert (mkS z₁) (insert (mkW j₁) {mkW j₂}))
      have hq'_mem : q' ∈ D := Set.mem_insert _ _
      have hz₁_mem : mkS z₁ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hj₁_mem : mkW j₁ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hj₂_mem : mkW j₂ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      have hD_conn : (B'.induce D).Connected := by
        have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
        have h1s : (B'.induce D).Adj ⟨mkW j₁, hj₁_mem⟩ ⟨mkS z₁, hz₁_mem⟩ := hz₁
        have hreach : ∀ d : D, (B'.induce D).Reachable d ⟨mkS z₁, hz₁_mem⟩ := by
          rintro ⟨_, rfl | rfl | rfl | rfl⟩
          · exact (show (B'.induce D).Adj ⟨q', hq'_mem⟩ ⟨mkS z₁, hz₁_mem⟩ from trivial).reachable
          · exact .refl _
          · exact h1s.reachable
          · exact (show (B'.induce D).Adj ⟨mkW j₂, hj₂_mem⟩ ⟨mkW j₁, hj₁_mem⟩
              from hj₁₂_compl.symm).reachable.trans h1s.reachable
        exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
      have hD_dom : ∀ v : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀,
          v ∈ D ∨ ∃ u ∈ D, B'.Adj u v := by
        rintro ⟨x | _ | j, hv⟩
        · exact Or.inl ((Subtype.ext (congrArg Sum.inl (show x = q₀ from hv)) :
            (⟨.inl x, hv⟩ : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀) = q') ▸ hq'_mem)
        · exact Or.inr ⟨q', hq'_mem, trivial⟩
        · by_cases hj1 : j = j₁; · exact Or.inl (hj1 ▸ hj₁_mem)
          by_cases hj2 : j = j₂; · exact Or.inl (hj2 ▸ hj₂_mem)
          by_cases ha1 : H.Adj j₁ j
          · exact Or.inr ⟨mkW j₂, hj₂_mem, Ne.symm hj2, fun ha2 => hnreach (ha1.reachable.trans ha2.symm.reachable)⟩
          · exact Or.inr ⟨mkW j₁, hj₁_mem, Ne.symm hj1, ha1⟩
      have hD_card : D.ncard ≤ 4 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans_eq (by rw [Set.ncard_singleton])) 1)) 1)
      exact (rootedConnectedDomNumber_le_ncard ⟨hD_conn, hD_dom⟩ hq'_mem).trans hD_card
    · obtain ⟨D, hD, hq'_mem, hcard⟩ := exists_min_rooted_cds (reducedGraph_connected B q₀) q'
      rw [← hcard]; by_contra! hlt
      have hge3 := missedSetBlock_reduced_three_le_ncard hp hδp hw H M hM_strict G_S
        (fun y => let ⟨j, hj, _⟩ := hC1 y y; ⟨j, hj⟩) hD hq'_mem
      obtain ⟨u₁, hu₁D, hu₁_ne⟩ : ∃ u₁ ∈ D, u₁ ≠ q' := by
        by_contra! h
        have := (Set.ncard_le_ncard (show D ⊆ {q'} from fun x hx => h x hx)
          (Set.toFinite _)).trans_eq (Set.ncard_singleton _); omega
      obtain ⟨u₂, hu₂D, hu₂_ne, hu₂₁_ne⟩ : ∃ u₂ ∈ D, u₂ ≠ q' ∧ u₂ ≠ u₁ := by
        by_contra! h
        have hsub : D ⊆ {q', u₁} := fun x hx => if hx' : x = q' then Or.inl hx' else Or.inr (h x hx hx')
        have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans_eq (by rw [Set.ncard_singleton])); omega
      have hsub3 : ∀ v ∈ D, v = q' ∨ v = u₁ ∨ v = u₂ := fun v hv => by
        by_contra! hne
        have hsub4 : ({q', u₁, u₂, v} : Set _) ⊆ D := by rintro z (rfl | rfl | rfl | rfl) <;> assumption
        have h4 : ({q', u₁, u₂, v} : Set _).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp [hu₁_ne.symm, hu₂_ne.symm, hne.1.symm]),
            Set.ncard_insert_of_notMem (by simp [hu₂₁_ne.symm, hne.2.1.symm]),
            Set.ncard_insert_of_notMem (by simp [hne.2.2.symm]), Set.ncard_singleton]
        have := Set.ncard_le_ncard hsub4 (Set.toFinite D); omega
      have hSW (z : Fin (δ - p)) (j : Fin w) (hzD : mkS z ∈ D) (hjD : mkW j ∈ D)
          (hDsub : ∀ v ∈ D, v = q' ∨ v = mkS z ∨ v = mkW j) : False := by
        obtain ⟨v, hvD, hadj⟩ := exists_adj_of_walk_ne
          (hD.1 ⟨mkW j, hjD⟩ ⟨q', hq'_mem⟩).some (fun h => by cases congrArg Subtype.val h)
        have hz_not_mem : z ∉ M j := by
          rcases hDsub v hvD with rfl | rfl | rfl
          · exact (B.portal_no_W q₀ j hadj.symm).elim
          · exact hadj
          · exact (B'.irrefl hadj).elim
        rcases hC2 j z with hzm | ⟨t, hHjt, hzt⟩
        · exact hz_not_mem hzm
        · rcases hD.2 (mkW t) with htD | ⟨v', hv'D, hadj'⟩
          · rcases hDsub (mkW t) htD with h | h | h
            · cases congrArg Subtype.val h
            · cases congrArg Subtype.val h
            · exact (H.ne_of_adj hHjt).symm (Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))
          · rcases hDsub v' hv'D with rfl | rfl | rfl
            · exact B.portal_no_W q₀ t hadj'
            · exact hadj' hzt
            · exact hadj'.2 hHjt
      have hne_q (u : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀)
          (hne : u ≠ q') (x : Fin p) (hx : u.1 = .inl x) : False :=
        hne (Subtype.ext (hx.trans (congrArg Sum.inl (by simpa [WiringBlock.reducedVerts, hx] using u.2))))
      rcases u₁ with ⟨x₁ | (y₁ | j₁), hu₁_prop⟩
      · exact hne_q ⟨.inl x₁, hu₁_prop⟩ hu₁_ne x₁ rfl
      · rcases u₂ with ⟨x₂ | (y₂ | j₂), hu₂_prop⟩
        · exact hne_q ⟨.inl x₂, hu₂_prop⟩ hu₂_ne x₂ rfl
        · obtain ⟨j, hj₁, hj₂⟩ := hC1 y₁ y₂
          rcases hD.2 (mkW j) with hjD | ⟨v, hvD, hadj⟩
          · rcases hsub3 (mkW j) hjD with h | h | h <;> cases congrArg Subtype.val h
          · rcases hsub3 v hvD with rfl | rfl | rfl
            · exact B.portal_no_W q₀ j hadj
            · exact hadj hj₁
            · exact hadj hj₂
        · exact hSW y₁ j₂ hu₁D hu₂D hsub3
      · rcases u₂ with ⟨x₂ | (y₂ | j₂), hu₂_prop⟩
        · exact hne_q ⟨.inl x₂, hu₂_prop⟩ hu₂_ne x₂ rfl
        · exact hSW y₂ j₁ hu₂D hu₁D fun v hv => by
            rcases hsub3 v hv with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
        · obtain ⟨v, hvD, hadj⟩ := exists_adj_of_walk_ne
            (hD.1 ⟨q', hq'_mem⟩ ⟨⟨.inr (.inr j₁), hu₁_prop⟩, hu₁D⟩).some (Ne.symm hu₁_ne)
          rcases hsub3 v hvD with rfl | rfl | rfl
          · exact B'.irrefl hadj
          · exact B.portal_no_W q₀ j₁ hadj
          · exact B.portal_no_W q₀ j₂ hadj
  rw [lemma2_wiring hL B hT (by simpa using hreg) assign q₀, hrcd]

end Prop4

end LinialCounterexamples
