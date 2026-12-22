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
  connected := by
    let G₀ : SimpleGraph (Fin p ⊕ Fin (δ - p) ⊕ Fin w) :=
      { Adj := missedSetAdj H M G_S
        symm := ⟨by
          rintro (p₁ | s₁ | w₁) (p₂ | s₂ | w₂) h <;>
            simp only [missedSetAdj] at h ⊢ <;>
            first | exact h.symm | exact h⟩
        loopless := ⟨by
          rintro (p₁ | s₁ | w₁) h <;> simp only [missedSetAdj] at h
          · exact h rfl
          · exact G_S.irrefl h
          · exact Hᶜ.irrefl h⟩ }
    have : Nonempty (Fin p ⊕ Fin (δ - p) ⊕ Fin w) := ⟨.inl ⟨0, hp⟩⟩
    let q₀ : Fin p := ⟨0, hp⟩
    have hreach : ∀ z : Fin p ⊕ Fin (δ - p) ⊕ Fin w, G₀.Reachable (.inl q₀) z := by
      rintro (x | y | j)
      · by_cases h : q₀ = x
        · subst h
          exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (G := G₀) h
      · exact SimpleGraph.Adj.reachable (G := G₀) trivial
      · obtain ⟨y, _, hy⟩ := Finset.exists_of_ssubset (hM_strict j)
        have h1 : G₀.Adj (.inl q₀) (.inr (.inl y)) := trivial
        have h2 : G₀.Adj (.inr (.inl y)) (.inr (.inr j)) := hy
        exact h1.reachable.trans h2.reachable
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  portal_clique := fun _ _ h => h
  portal_complete_S := fun _ _ => trivial
  portal_no_W := fun _ _ h => h

section Prop4

private lemma degree_congr {V : Type*} {G : SimpleGraph V} {v : V}
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ := by
  cases Subsingleton.elim f₁ f₂
  rfl

open Classical in
private lemma missedSetBlock_S_degree {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p)))
    (y : Fin (δ - p)) :
    (missedSetBlock hp hδp hw H M hM_strict G_S).graph.degree (.inr (.inl y)) =
      p + (w - missCount M y) + G_S.degree y := by
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let T_miss : Finset (Fin w) := Finset.univ.filter (fun j : Fin w => y ∉ M j)
  let e : B.graph.neighborFinset (.inr (.inl y)) ≃ Fin p ⊕ T_miss ⊕ G_S.neighborFinset y :=
    { toFun := fun ⟨z, hz⟩ =>
        match z, hz with
        | .inl x, _ => .inl x
        | .inr (.inl y'), hz =>
          .inr (.inr ⟨y', (G_S.mem_neighborFinset y y').mpr ((B.graph.mem_neighborFinset _ _).mp hz)⟩)
        | .inr (.inr j), hz =>
          .inr (.inl ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, (B.graph.mem_neighborFinset _ _).mp hz⟩⟩)
      invFun := fun
        | .inl x => ⟨.inl x, (B.graph.mem_neighborFinset _ _).mpr trivial⟩
        | .inr (.inl ⟨j, hj⟩) =>
          ⟨.inr (.inr j), (B.graph.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hj).2⟩
        | .inr (.inr ⟨y', hy'⟩) =>
          ⟨.inr (.inl y'), (B.graph.mem_neighborFinset _ _).mpr ((G_S.mem_neighborFinset y y').mp hy')⟩
      left_inv := by rintro ⟨x | y' | j, hz⟩ <;> rfl
      right_inv := by rintro (x | ⟨j, hj⟩ | ⟨y', hy'⟩) <;> rfl }
  have hcard : B.graph.degree (.inr (.inl y)) =
      Fintype.card (Fin p ⊕ T_miss ⊕ G_S.neighborFinset y) := by
    rw [← B.graph.card_neighborFinset_eq_degree,
      ← Fintype.card_coe (B.graph.neighborFinset (.inr (.inl y)))]
    exact Fintype.card_congr e
  have hmiss : T_miss.card = w - missCount M y := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w)))
      (p := fun j => y ∈ M j)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change missCount M y + T_miss.card = w at hsum
    omega
  rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe, hmiss, G_S.card_neighborFinset_eq_degree, ← add_assoc]

open Classical in
private lemma missedSetBlock_W_degree {p δ w : ℕ} (hp : 1 ≤ p) (hδp : p < δ) (hw : 2 ≤ w)
    (H : SimpleGraph (Fin w)) [DecidableRel H.Adj] (M : Fin w → Finset (Fin (δ - p)))
    (hM_strict : ∀ j, M j ⊂ Finset.univ) (G_S : SimpleGraph (Fin (δ - p)))
    (j : Fin w) :
    (missedSetBlock hp hδp hw H M hM_strict G_S).graph.degree (.inr (.inr j)) =
      (δ - p - (M j).card) + (w - 1 - H.degree j) := by
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let M_compl : Finset (Fin (δ - p)) := (M j)ᶜ
  let e : B.graph.neighborFinset (.inr (.inr j)) ≃ M_compl ⊕ Hᶜ.neighborFinset j :=
    { toFun := fun ⟨z, hz⟩ =>
        match z, hz with
        | .inl x, hz => False.elim ((B.graph.mem_neighborFinset _ _).mp hz)
        | .inr (.inl y), hz =>
          .inl ⟨y, Finset.mem_compl.mpr ((B.graph.mem_neighborFinset _ _).mp hz)⟩
        | .inr (.inr j'), hz =>
          .inr ⟨j', (Hᶜ.mem_neighborFinset j j').mpr ((B.graph.mem_neighborFinset _ _).mp hz)⟩
      invFun := fun
        | .inl ⟨y, hy⟩ =>
          ⟨.inr (.inl y), (B.graph.mem_neighborFinset _ _).mpr (Finset.mem_compl.mp hy)⟩
        | .inr ⟨j', hj'⟩ =>
          ⟨.inr (.inr j'), (B.graph.mem_neighborFinset _ _).mpr ((Hᶜ.mem_neighborFinset j j').mp hj')⟩
      left_inv := by
        rintro ⟨x | y | j', hz⟩
        · exact False.elim ((B.graph.mem_neighborFinset _ _).mp hz)
        · rfl
        · rfl
      right_inv := by rintro (⟨y, hy⟩ | ⟨j', hj'⟩) <;> rfl }
  have hcard : B.graph.degree (.inr (.inr j)) =
      Fintype.card (M_compl ⊕ Hᶜ.neighborFinset j) := by
    rw [← B.graph.card_neighborFinset_eq_degree,
      ← Fintype.card_coe (B.graph.neighborFinset (.inr (.inr j)))]
    exact Fintype.card_congr e
  have hH_compl : Hᶜ.degree j = w - 1 - H.degree j := by
    have hdisj : Disjoint (H.neighborFinset j) (Hᶜ.neighborFinset j) := by
      rw [Finset.disjoint_left]
      intro j' h1 h2
      exact ((Hᶜ.mem_neighborFinset j j').mp h2).2 ((H.mem_neighborFinset j j').mp h1)
    have hunion : H.neighborFinset j ∪ Hᶜ.neighborFinset j = Finset.univ.erase j := by
      ext j'
      simp only [Finset.mem_union, H.mem_neighborFinset, Hᶜ.mem_neighborFinset,
        Finset.mem_erase, Finset.mem_univ, and_true, SimpleGraph.compl_adj]
      constructor
      · rintro (hadj | ⟨hne, _⟩)
        · exact (H.ne_of_adj hadj).symm
        · exact hne.symm
      · intro hne
        by_cases hadj : H.Adj j j'
        · exact Or.inl hadj
        · exact Or.inr ⟨hne.symm, hadj⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      H.card_neighborFinset_eq_degree, Hᶜ.card_neighborFinset_eq_degree] at hsum
    omega
  rw [hcard, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, Hᶜ.card_neighborFinset_eq_degree, hH_compl]

private lemma exists_adj_of_walk_ne {V : Type*} {G : SimpleGraph V} {D : Set V}
    {a b : D} (w : (G.induce D).Walk a b) (hne : a.1 ≠ b.1) :
    ∃ v ∈ D, G.Adj a.1 v := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | @cons _ v _ hadj _ => exact ⟨v.1, v.2, hadj⟩

private lemma ncard_le_two_imp_subset_pair {α : Type*} [Finite α] {D : Set α} {a b : α}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hcard : D.ncard ≤ 2) :
    ∀ x ∈ D, x = a ∨ x = b := by
  intro x hx
  by_contra! hne
  have hsub : ({a, b, x} : Set α) ⊆ D := by
    rintro z (rfl | rfl | rfl) <;> assumption
  have h3 : ({a, b, x} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hne.1.symm]),
      Set.ncard_insert_of_notMem (by simp [hne.2.symm]), Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite D)
  omega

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
  let B' := B.reducedGraph q₀
  let q' := WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) (Fin w) q₀
  let mkS : Fin (δ - p) → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
    fun y => ⟨.inr (.inl y), trivial⟩
  let mkW : Fin w → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀ :=
    fun j => ⟨.inr (.inr j), trivial⟩
  by_contra! hlt
  have hle2 : D.ncard ≤ 2 := by omega
  let j₀ : Fin w := ⟨0, by omega⟩
  have hex_u : ∃ u ∈ D, u ≠ q' := by
    rcases hD.2 (mkW j₀) with hj₀D | ⟨u, huD, hadj⟩
    · refine ⟨mkW j₀, hj₀D, ?_⟩
      intro h
      have h' := congrArg Subtype.val h
      dsimp [mkW, q'] at h'
      cases h'
    · refine ⟨u, huD, ?_⟩
      intro h
      subst h
      exact B.portal_no_W q₀ j₀ hadj
  obtain ⟨u, huD, hu_ne⟩ := hex_u
  have hsub := ncard_le_two_imp_subset_pair hq' huD (Ne.symm hu_ne) hle2
  rcases hu_val : u.1 with x | (z | j)
  · have hxq : x = q₀ := by simpa [WiringBlock.reducedVerts, hu_val] using u.2
    exact hu_ne (Subtype.ext (hu_val.trans (congrArg Sum.inl hxq)))
  · obtain ⟨j, hj⟩ := hcov z
    rcases hD.2 (mkW j) with hjD | ⟨v, hvD, hadj⟩
    · rcases hsub (mkW j) hjD with hq_eq | hu_eq
      · have h' := congrArg Subtype.val hq_eq
        dsimp [mkW, q'] at h'
        cases h'
      · have h' := congrArg Subtype.val hu_eq
        rw [hu_val] at h'
        cases h'
    · rcases hsub v hvD with hv_eq | hv_eq
      · rw [hv_eq] at hadj
        exact B.portal_no_W q₀ j hadj
      · rw [hv_eq] at hadj
        change B.graph.Adj u.1 (.inr (.inr j)) at hadj
        rw [hu_val] at hadj
        exact hadj hj
  · obtain ⟨walk⟩ := hD.1 ⟨q', hq'⟩ ⟨u, huD⟩
    obtain ⟨v, hvD, hadj⟩ := exists_adj_of_walk_ne walk (Ne.symm hu_ne)
    rcases hsub v hvD with hv_eq | hv_eq
    · rw [hv_eq] at hadj
      exact B'.irrefl hadj
    · rw [hv_eq] at hadj
      change B.graph.Adj (.inl q₀) u.1 at hadj
      rw [hu_val] at hadj
      exact B.portal_no_W q₀ j hadj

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
  have hdeg_portal : ∀ (i : V_T) (x : Fin p), G.degree (i, .inl x) = δ := by
    intro i x
    rw [wiredGraph_portal_degree B hreg' assign i x, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdeg_S : ∀ (i : V_T) (y : Fin (δ - p)), δ ≤ G.degree (i, .inr (.inl y)) := by
    intro i y
    rw [wiredGraph_nonportal_degree B assign i (.inl y),
      missedSetBlock_S_degree hp hδp hw H M hM_strict G_S y]
    have hK : ∀ f : Fintype (G_S.neighborSet y), @SimpleGraph.degree _ G_S y f = δ - p - 1 := by
      intro f
      rw [degree_congr f _]
      convert SimpleGraph.complete_graph_degree (V := Fin (δ - p)) y
      simp
    have hu := hc_upper y
    rw [hK _]
    omega
  have hdeg_W : ∀ (i : V_T) (j : Fin w), G.degree (i, .inr (.inr j)) = δ := by
    intro i j
    rw [wiredGraph_nonportal_degree B assign i (.inr j),
      missedSetBlock_W_degree hp hδp hw H M hM_strict G_S j]
    have hcard_le : (M j).card ≤ δ - p := by simpa using Finset.card_le_univ (M j)
    have hmc := hM_card j
    omega
  obtain ⟨i₀⟩ := hT.nonempty
  have : Nonempty (V_T × (Fin p ⊕ Fin (δ - p) ⊕ Fin w)) := ⟨(i₀, .inl ⟨0, hp⟩)⟩
  refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree G δ ?_)
  · exact (G.minDegree_le_degree (i₀, .inl ⟨0, hp⟩)).trans_eq (hdeg_portal i₀ ⟨0, hp⟩)
  · rintro ⟨i, x | y | j⟩
    · exact (hdeg_portal i x).ge
    · exact hdeg_S i y
    · exact (hdeg_W i j).ge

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
  have _ := hL
  have _ := hT
  let d : Fin (δ - p) → ℕ :=
    fun y => Int.toNat (((δ - p : ℕ) : ℤ) - (w : ℤ) + (missCount M y : ℤ))
  have hd_int : ∀ y : Fin (δ - p),
      ((d y : ℕ) : ℤ) = ((δ - p : ℕ) : ℤ) - (w : ℤ) + (missCount M y : ℤ) := by
    intro y
    have h := hc_lower y
    exact Int.toNat_of_nonneg (by omega)
  have hle : ∀ y : Fin (δ - p), d y ≤ (δ - p) - 1 := by
    intro y
    have hy := hd_int y
    have hu := hc_upper y
    omega
  have hdiff : ∀ y₁ y₂ : Fin (δ - p), d y₁ ≤ d y₂ + 1 := by
    intro y₁ y₂
    have h1 := hd_int y₁
    have h2 := hd_int y₂
    have hd := hc_diff y₁ y₂
    omega
  have hdouble : ∑ y : Fin (δ - p), missCount M y = ∑ j : Fin w, (M j).card := by
    simp only [missCount, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp
  have hsum_int : ((∑ y : Fin (δ - p), d y : ℕ) : ℤ) =
      ((δ - p : ℕ) : ℤ) * (((δ - p : ℕ) : ℤ) - (w : ℤ)) + ∑ j : Fin w, ((M j).card : ℤ) := by
    rw [Nat.cast_sum]
    simp_rw [hd_int]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Nat.cast_sum, hdouble, Nat.cast_sum]
  have heven : Even (∑ y : Fin (δ - p), d y) := by
    have hpar_sum : Even ((∑ y : Fin (δ - p), d y : ℕ) : ℤ) := hsum_int ▸ hpar
    obtain ⟨k, hk⟩ := hpar_sum
    have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    refine ⟨k.toNat, Int.ofNat.inj ?_⟩
    change ((∑ y : Fin (δ - p), d y : ℕ) : ℤ) = ((k.toNat + k.toNat : ℕ) : ℤ)
    rw [Nat.cast_add, hk_eq, hk]
  obtain ⟨G_S, hG_S⟩ := SimpleGraph.exists_degree_eq_of_sub_le_one (by omega : 1 ≤ δ - p) d hle
    hdiff heven
  let B := missedSetBlock hp hδp hw H M hM_strict G_S
  let G := wiredGraph B T assign
  have hreg' : T.IsRegularOfDegree (Fintype.card (Fin p)) := by simpa using hreg
  refine ⟨G_S, ?_⟩
  rintro ⟨i, x | y | j⟩
  · rw [wiredGraph_portal_degree B hreg' assign i x, Fintype.card_fin, Fintype.card_fin]
    omega
  · rw [wiredGraph_nonportal_degree B assign i (.inl y),
      missedSetBlock_S_degree hp hδp hw H M hM_strict G_S y, hG_S y]
    have hy := hd_int y
    have hu := hc_upper y
    omega
  · rw [wiredGraph_nonportal_degree B assign i (.inr j),
      missedSetBlock_W_degree hp hδp hw H M hM_strict G_S j]
    have hcard_le : (M j).card ≤ δ - p := by simpa using Finset.card_le_univ (M j)
    have hmc := hM_card j
    omega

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
      let D : Set (WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀) :=
        insert q' (insert (mkS z₀) {mkW j₀})
      have hq'_mem : q' ∈ D := Set.mem_insert _ _
      have hz₀_mem : mkS z₀ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hj₀_mem : mkW j₀ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
      have hD_conn : (B'.induce D).Connected := by
        have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
        have hreach : ∀ d : D, (B'.induce D).Reachable d ⟨mkS z₀, hz₀_mem⟩ := by
          rintro ⟨d, hd⟩
          rcases hd with rfl | rfl | rfl
          · exact (show (B'.induce D).Adj ⟨q', hq'_mem⟩ ⟨mkS z₀, hz₀_mem⟩ from trivial).reachable
          · exact SimpleGraph.Reachable.refl _
          · exact (show (B'.induce D).Adj ⟨mkW j₀, hj₀_mem⟩ ⟨mkS z₀, hz₀_mem⟩ from hz₀).reachable
        exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
      have hD_dom : ∀ v : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀,
          v ∈ D ∨ ∃ u ∈ D, B'.Adj u v := by
        rintro ⟨x | y | j, hv⟩
        · have hxq : x = q₀ := hv
          subst hxq
          exact Or.inl hq'_mem
        · exact Or.inr ⟨q', hq'_mem, trivial⟩
        · by_cases hj : j = j₀
          · subst hj
            exact Or.inl hj₀_mem
          · exact Or.inr ⟨mkW j₀, hj₀_mem, ⟨Ne.symm hj, by simp [hH]⟩⟩
      have hD_card : D.ncard ≤ 3 := by
        calc D.ncard
          _ ≤ (insert (mkS z₀) ({mkW j₀} : Set _)).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ ({mkW j₀} : Set _).ncard + 1 + 1 :=
              Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
          _ = 3 := by rw [Set.ncard_singleton]
      exact (rootedConnectedDomNumber_le_ncard ⟨hD_conn, hD_dom⟩ hq'_mem).trans hD_card
    · obtain ⟨D, hD, hq'_mem, hcard⟩ := exists_min_rooted_cds (reducedGraph_connected B q₀) q'
      rw [← hcard]
      exact missedSetBlock_reduced_three_le_ncard hp hδp hw H M hM_strict G_S hcov hD hq'_mem
  have hreg' : T.IsRegularOfDegree (Fintype.card (Fin p)) := by simpa using hreg
  rw [lemma2_wiring hL B hT hreg' assign q₀, hrcd]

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
      have hex_unreach : ∃ j₁ j₂ : Fin w, ¬ H.Reachable j₁ j₂ := by
        by_contra! hreach
        exact hH ⟨hreach⟩
      obtain ⟨j₁, j₂, hnreach⟩ := hex_unreach
      have hj₁₂_ne : j₁ ≠ j₂ := fun h => hnreach (h ▸ SimpleGraph.Reachable.refl _)
      have hj₁₂_compl : Hᶜ.Adj j₁ j₂ :=
        ⟨hj₁₂_ne, fun hadj => hnreach hadj.reachable⟩
      have hcoverW : ∀ j : Fin w, j ≠ j₁ → j ≠ j₂ → Hᶜ.Adj j₁ j ∨ Hᶜ.Adj j₂ j := by
        intro j hj1 hj2
        by_contra! hnot
        have hadj1 : H.Adj j₁ j := by
          by_contra hna
          exact hnot.1 ⟨hj1.symm, hna⟩
        have hadj2 : H.Adj j₂ j := by
          by_contra hna
          exact hnot.2 ⟨hj2.symm, hna⟩
        exact hnreach (hadj1.reachable.trans hadj2.symm.reachable)
      obtain ⟨z₁, _, hz₁⟩ := Finset.exists_of_ssubset (hM_strict j₁)
      let D : Set (WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀) :=
        insert q' (insert (mkS z₁) (insert (mkW j₁) {mkW j₂}))
      have hq'_mem : q' ∈ D := Set.mem_insert _ _
      have hz₁_mem : mkS z₁ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hj₁_mem : mkW j₁ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hj₂_mem : mkW j₂ ∈ D :=
        Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      have hD_conn : (B'.induce D).Connected := by
        have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
        have hreach : ∀ d : D, (B'.induce D).Reachable d ⟨mkS z₁, hz₁_mem⟩ := by
          rintro ⟨d, hd⟩
          rcases hd with rfl | rfl | rfl | rfl
          · exact (show (B'.induce D).Adj ⟨q', hq'_mem⟩ ⟨mkS z₁, hz₁_mem⟩ from trivial).reachable
          · exact SimpleGraph.Reachable.refl _
          · exact (show (B'.induce D).Adj ⟨mkW j₁, hj₁_mem⟩ ⟨mkS z₁, hz₁_mem⟩ from hz₁).reachable
          · have h21 : (B'.induce D).Adj ⟨mkW j₂, hj₂_mem⟩ ⟨mkW j₁, hj₁_mem⟩ :=
              hj₁₂_compl.symm
            have h1s : (B'.induce D).Adj ⟨mkW j₁, hj₁_mem⟩ ⟨mkS z₁, hz₁_mem⟩ := hz₁
            exact h21.reachable.trans h1s.reachable
        exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
      have hD_dom : ∀ v : WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) (Fin w) q₀,
          v ∈ D ∨ ∃ u ∈ D, B'.Adj u v := by
        rintro ⟨x | y | j, hv⟩
        · have hxq : x = q₀ := hv
          subst hxq
          exact Or.inl hq'_mem
        · exact Or.inr ⟨q', hq'_mem, trivial⟩
        · by_cases hj1 : j = j₁
          · subst hj1
            exact Or.inl hj₁_mem
          · by_cases hj2 : j = j₂
            · subst hj2
              exact Or.inl hj₂_mem
            · rcases hcoverW j hj1 hj2 with hadj1 | hadj2
              · exact Or.inr ⟨mkW j₁, hj₁_mem, hadj1⟩
              · exact Or.inr ⟨mkW j₂, hj₂_mem, hadj2⟩
      have hD_card : D.ncard ≤ 4 := by
        calc D.ncard
          _ ≤ (insert (mkS z₁) (insert (mkW j₁) ({mkW j₂} : Set _))).ncard + 1 :=
              Set.ncard_insert_le _ _
          _ ≤ (insert (mkW j₁) ({mkW j₂} : Set _)).ncard + 1 + 1 :=
              Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
          _ ≤ ({mkW j₂} : Set _).ncard + 1 + 1 + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_insert_le _ _) 1) 1
          _ = 4 := by rw [Set.ncard_singleton]
      exact (rootedConnectedDomNumber_le_ncard ⟨hD_conn, hD_dom⟩ hq'_mem).trans hD_card
    · obtain ⟨D, hD, hq'_mem, hcard⟩ := exists_min_rooted_cds (reducedGraph_connected B q₀) q'
      rw [← hcard]
      by_contra! hlt
      have hle3 : D.ncard ≤ 3 := by omega
      have hcov : ∀ y : Fin (δ - p), ∃ j : Fin w, y ∈ M j := fun y =>
        let ⟨j, hj, _⟩ := hC1 y y; ⟨j, hj⟩
      have hge3 : 3 ≤ D.ncard :=
        missedSetBlock_reduced_three_le_ncard hp hδp hw H M hM_strict G_S hcov hD hq'_mem
      have hex_u1 : ∃ u₁ ∈ D, u₁ ≠ q' := by
        by_contra! hnone
        have hsub1 : D ⊆ {q'} := fun x hx => hnone x hx
        have hle1 : D.ncard ≤ 1 := by
          calc D.ncard
            _ ≤ ({q'} : Set _).ncard := Set.ncard_le_ncard hsub1 (Set.toFinite _)
            _ = 1 := Set.ncard_singleton _
        omega
      obtain ⟨u₁, hu₁D, hu₁_ne⟩ := hex_u1
      have hex_u2 : ∃ u₂ ∈ D, u₂ ≠ q' ∧ u₂ ≠ u₁ := by
        by_contra! hnone
        have hsub2 : D ⊆ {q', u₁} := by
          intro x hx
          by_cases hxq : x = q'
          · exact Or.inl hxq
          · exact Or.inr (hnone x hx hxq)
        have hle2 : D.ncard ≤ 2 := by
          calc D.ncard
            _ ≤ ({q', u₁} : Set _).ncard := Set.ncard_le_ncard hsub2 (Set.toFinite _)
            _ ≤ ({u₁} : Set _).ncard + 1 := Set.ncard_insert_le _ _
            _ = 2 := by rw [Set.ncard_singleton]
        omega
      obtain ⟨u₂, hu₂D, hu₂_ne, hu₂₁_ne⟩ := hex_u2
      have hsub3 : ∀ v ∈ D, v = q' ∨ v = u₁ ∨ v = u₂ := by
        intro v hv
        by_contra! hne
        have hsub4 : ({q', u₁, u₂, v} : Set _) ⊆ D := by
          rintro z (rfl | rfl | rfl | rfl) <;> assumption
        have h4 : ({q', u₁, u₂, v} : Set _).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp [hu₁_ne.symm, hu₂_ne.symm, hne.1.symm]),
            Set.ncard_insert_of_notMem (by simp [hu₂₁_ne.symm, hne.2.1.symm]),
            Set.ncard_insert_of_notMem (by simp [hne.2.2.symm]),
            Set.ncard_singleton]
        have hle4 := Set.ncard_le_ncard hsub4 (Set.toFinite D)
        omega
      have hSW : ∀ (z : Fin (δ - p)) (j : Fin w),
          mkS z ∈ D → mkW j ∈ D → (∀ v ∈ D, v = q' ∨ v = mkS z ∨ v = mkW j) → False := by
        intro z j hzD hjD hDsub
        have hz_not_mem : z ∉ M j := by
          obtain ⟨walk⟩ := hD.1 ⟨mkW j, hjD⟩ ⟨q', hq'_mem⟩
          have hne : mkW j ≠ q' := by
            intro h
            have h' := congrArg Subtype.val h
            dsimp [mkW, q'] at h'
            cases h'
          obtain ⟨v, hvD, hadj⟩ := exists_adj_of_walk_ne walk hne
          have hv_ne : v ≠ mkW j := fun h => B'.irrefl (h ▸ hadj)
          rcases hDsub v hvD with hq_eq | hz_eq | hj_eq
          · rw [hq_eq] at hadj
            exact False.elim (B.portal_no_W q₀ j hadj.symm)
          · change B.graph.Adj (.inr (.inr j)) v.1 at hadj
            rw [hz_eq] at hadj
            exact hadj
          · exact False.elim (hv_ne hj_eq)
        rcases hC2 j z with hzm | ⟨t, hHjt, hzt⟩
        · exact hz_not_mem hzm
        · have hjt_ne : j ≠ t := H.ne_of_adj hHjt
          rcases hD.2 (mkW t) with htD | ⟨v, hvD, hadj⟩
          · rcases hDsub (mkW t) htD with hq_eq | hz_eq | hj_eq
            · have h' := congrArg Subtype.val hq_eq; dsimp [mkW, q'] at h'; cases h'
            · have h' := congrArg Subtype.val hz_eq; dsimp [mkW, mkS] at h'; cases h'
            · have h' := congrArg Subtype.val hj_eq
              dsimp [mkW] at h'
              exact hjt_ne.symm (Sum.inr.inj (Sum.inr.inj h'))
          · rcases hDsub v hvD with hv_eq | hv_eq | hv_eq
            · rw [hv_eq] at hadj
              exact B.portal_no_W q₀ t hadj
            · rw [hv_eq] at hadj
              exact hadj hzt
            · rw [hv_eq] at hadj
              exact hadj.2 hHjt
      rcases hu₁_val : u₁.1 with x₁ | (y₁ | j₁)
      · have hxq : x₁ = q₀ := by simpa [WiringBlock.reducedVerts, hu₁_val] using u₁.2
        exact hu₁_ne (Subtype.ext (hu₁_val.trans (congrArg Sum.inl hxq)))
      · rcases hu₂_val : u₂.1 with x₂ | (y₂ | j₂)
        · have hxq : x₂ = q₀ := by simpa [WiringBlock.reducedVerts, hu₂_val] using u₂.2
          exact hu₂_ne (Subtype.ext (hu₂_val.trans (congrArg Sum.inl hxq)))
        · obtain ⟨j, hj₁, hj₂⟩ := hC1 y₁ y₂
          rcases hD.2 (mkW j) with hjD | ⟨v, hvD, hadj⟩
          · rcases hsub3 (mkW j) hjD with hq_eq | hu1_eq | hu2_eq
            · have h' := congrArg Subtype.val hq_eq; dsimp [mkW, q'] at h'; cases h'
            · have h' := congrArg Subtype.val hu1_eq; rw [hu₁_val] at h'; cases h'
            · have h' := congrArg Subtype.val hu2_eq; rw [hu₂_val] at h'; cases h'
          · rcases hsub3 v hvD with hv_eq | hv_eq | hv_eq
            · rw [hv_eq] at hadj
              exact B.portal_no_W q₀ j hadj
            · rw [hv_eq] at hadj
              change B.graph.Adj u₁.1 (.inr (.inr j)) at hadj
              rw [hu₁_val] at hadj
              exact hadj hj₁
            · rw [hv_eq] at hadj
              change B.graph.Adj u₂.1 (.inr (.inr j)) at hadj
              rw [hu₂_val] at hadj
              exact hadj hj₂
        · have hu1_eq : u₁ = mkS y₁ := Subtype.ext hu₁_val
          have hu2_eq : u₂ = mkW j₂ := Subtype.ext hu₂_val
          exact hSW y₁ j₂ (by rwa [← hu1_eq]) (by rwa [← hu2_eq]) fun v hv => by
            simpa [hu1_eq, hu2_eq] using hsub3 v hv
      · rcases hu₂_val : u₂.1 with x₂ | (y₂ | j₂)
        · have hxq : x₂ = q₀ := by simpa [WiringBlock.reducedVerts, hu₂_val] using u₂.2
          exact hu₂_ne (Subtype.ext (hu₂_val.trans (congrArg Sum.inl hxq)))
        · have hu1_eq : u₁ = mkW j₁ := Subtype.ext hu₁_val
          have hu2_eq : u₂ = mkS y₂ := Subtype.ext hu₂_val
          exact hSW y₂ j₁ (by rwa [← hu2_eq]) (by rwa [← hu1_eq]) fun v hv => by
            rcases hsub3 v hv with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (h.trans hu1_eq))
            · exact Or.inr (Or.inl (h.trans hu2_eq))
        · obtain ⟨walk⟩ := hD.1 ⟨q', hq'_mem⟩ ⟨u₁, hu₁D⟩
          obtain ⟨v, hvD, hadj⟩ := exists_adj_of_walk_ne walk (Ne.symm hu₁_ne)
          have hv_ne : v ≠ q' := fun h => B'.irrefl (h ▸ hadj)
          rcases hsub3 v hvD with hv_eq | hv_eq | hv_eq
          · exact hv_ne hv_eq
          · rw [hv_eq] at hadj
            change B.graph.Adj (.inl q₀) u₁.1 at hadj
            rw [hu₁_val] at hadj
            exact B.portal_no_W q₀ j₁ hadj
          · rw [hv_eq] at hadj
            change B.graph.Adj (.inl q₀) u₂.1 at hadj
            rw [hu₂_val] at hadj
            exact B.portal_no_W q₀ j₂ hadj
  have hreg' : T.IsRegularOfDegree (Fintype.card (Fin p)) := by simpa using hreg
  rw [lemma2_wiring hL B hT hreg' assign q₀, hrcd]

end Prop4

end LinialCounterexamples
