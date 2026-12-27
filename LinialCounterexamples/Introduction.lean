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

private lemma isLeaf_map_iff {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (e : T₁ ≃g T₂) (v : V) :
    IsLeaf T₁ v ↔ IsLeaf T₂ (e v) := by
  refine ⟨fun ⟨w, hw, hu⟩ => ⟨e w, e.map_adj_iff.mpr hw, fun w' hw' => ?_⟩,
    fun ⟨w', hw', hu⟩ => ⟨e.symm w', e.map_adj_iff.mp (by simpa using hw'),
      fun u hu' => e.injective <| by simpa using hu (e u) (e.map_adj_iff.mpr hu')⟩⟩
  simpa using congrArg e (hu (e.symm w') (e.map_adj_iff.mp (by simpa using hw')))

private lemma leafCount_le_card {V : Type*} [Fintype V] (T : SimpleGraph V) :
    leafCount T ≤ Fintype.card V := by
  classical
  exact (Finset.card_filter_le Finset.univ (IsLeaf T)).trans (by simp)

private lemma bddAbove_leafCount_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k } :=
  ⟨Fintype.card V, by rintro k ⟨T, _, _, rfl⟩; exact leafCount_le_card T⟩

theorem isLeaf_iff_degree_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (v : V) :
    IsLeaf T v ↔ T.degree v = 1 :=
  T.degree_eq_one_iff_existsUnique_adj.symm

theorem leafCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (e : T₁ ≃g T₂) :
    leafCount T₁ = leafCount T₂ := by
  unfold leafCount
  refine Finset.card_bij (fun v _ => e v)
    (fun v hv => by simpa using (isLeaf_map_iff e v).mp (by simpa using hv))
    (fun _ _ _ _ h => e.injective h)
    (fun w hw => ⟨e.symm w, by
      simpa using (isLeaf_map_iff e (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩)

private lemma maxLeaves_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    maxLeaves G₁ ≤ maxLeaves G₂ := by
  refine csSup_le' ?_
  rintro k ⟨T₁, hle, hT₁, rfl⟩
  let eT : T₁.comap e.symm ≃g T₁ := SimpleGraph.Iso.comap e.symm.toEquiv T₁
  exact (leafCount_eq_of_iso eT) ▸ le_csSup (bddAbove_leafCount_set G₂)
    ⟨T₁.comap e.symm, fun _ _ h => e.symm.map_adj_iff.mp (hle h), eT.isTree_iff.mpr hT₁, rfl⟩

theorem maxLeaves_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    maxLeaves G₁ = maxLeaves G₂ :=
  le_antisymm (maxLeaves_le_of_iso e) (maxLeaves_le_of_iso e.symm)

theorem isConnectedDominatingSet_iff_of_iso {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (C : Set V) :
    IsConnectedDominatingSet G₁ C ↔ IsConnectedDominatingSet G₂ (e '' C) := by
  have hbij : Set.BijOn e C (e '' C) :=
    ⟨Set.mapsTo_image e C, e.injective.injOn, Set.surjOn_image e C⟩
  refine and_congr (e.induce hbij).connected_iff ⟨fun hdom w => ?_, fun hdom v => ?_⟩
  · rcases hdom (e.symm w) with hv | ⟨u, hu, hadj⟩
    · exact Or.inl ⟨e.symm w, hv, e.apply_symm_apply w⟩
    · exact Or.inr ⟨e u, Set.mem_image_of_mem e hu, by simpa using e.map_adj_iff.mpr hadj⟩
  · rcases hdom (e v) with ⟨u, hu, heq⟩ | ⟨_, ⟨u, hu, rfl⟩, hadj⟩
    · exact Or.inl (e.injective heq ▸ hu)
    · exact Or.inr ⟨u, hu, e.map_adj_iff.mp hadj⟩

private lemma connectedDomNumber_set_subset {A B : Type*} [Finite A] [Finite B]
    {H₁ : SimpleGraph A} {H₂ : SimpleGraph B} (f : H₁ ≃g H₂) :
    { k : ℕ | ∃ C : Set A, IsConnectedDominatingSet H₁ C ∧ C.ncard = k } ⊆
    { k : ℕ | ∃ C : Set B, IsConnectedDominatingSet H₂ C ∧ C.ncard = k } := by
  rintro k ⟨C, hC, rfl⟩
  exact ⟨f '' C, (isConnectedDominatingSet_iff_of_iso f C).mp hC,
    Set.ncard_image_of_injective C f.injective⟩

theorem connectedDomNumber_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    connectedDomNumber G₁ = connectedDomNumber G₂ :=
  congrArg sInf (Set.Subset.antisymm
    (connectedDomNumber_set_subset e) (connectedDomNumber_set_subset e.symm))

theorem exists_spanning_tree_leafCount_eq_maxLeaves {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = maxLeaves G := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hmem : maxLeaves G ∈
      { k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k } :=
    Nat.sSup_mem ⟨leafCount T, T, hTG, hT, rfl⟩ (bddAbove_leafCount_set G)
  exact hmem

theorem leafCount_le_maxLeaves {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hle : T ≤ G) (hT : T.IsTree) :
    leafCount T ≤ maxLeaves G :=
  le_csSup (bddAbove_leafCount_set G) ⟨T, hle, hT, rfl⟩

private lemma isConnectedDominatingSet_univ {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    IsConnectedDominatingSet G Set.univ :=
  ⟨G.induceUnivIso.connected_iff.mpr hG, fun v => Or.inl (Set.mem_univ v)⟩

private lemma isConnectedDominatingSet_connected {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : IsConnectedDominatingSet G C) : G.Connected := by
  obtain ⟨c0, _⟩ := hC.1.nonempty
  have : Nonempty V := ⟨c0⟩
  have hreachC : ∀ w : V, ∃ c : C, G.Reachable w c.1 := fun w =>
    (hC.2 w).elim (fun hw => ⟨⟨w, hw⟩, .refl w⟩) (fun ⟨c, hc, hadj⟩ => ⟨⟨c, hc⟩, hadj.symm.reachable⟩)
  exact ⟨fun u v => by
    obtain ⟨cu, huc⟩ := hreachC u
    obtain ⟨cv, hvc⟩ := hreachC v
    exact huc.trans (((hC.1 cu cv).map (SimpleGraph.Embedding.induce C).toHom).trans hvc.symm)⟩

theorem exists_min_connectedDominatingSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = connectedDomNumber G := by
  have hmem : connectedDomNumber G ∈
      { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = k } :=
    Nat.sInf_mem ⟨(Set.univ : Set V).ncard, Set.univ, isConnectedDominatingSet_univ hG, rfl⟩
  exact hmem

theorem connectedDomNumber_le_ncard {V : Type*} [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : IsConnectedDominatingSet G C) :
    connectedDomNumber G ≤ C.ncard :=
  Nat.sInf_le ⟨C, hC, rfl⟩

theorem one_le_connectedDomNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    1 ≤ connectedDomNumber G := by
  obtain ⟨C, hC, hcard⟩ := exists_min_connectedDominatingSet hG
  obtain ⟨c, hc⟩ := hC.1.nonempty
  exact hcard ▸ (Set.ncard_pos (Set.toFinite C)).mpr ⟨c, hc⟩

theorem connectedDomNumber_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} :
    connectedDomNumber G ≤ Fintype.card V := by
  by_cases hG : G.Connected
  · exact (connectedDomNumber_le_ncard (isConnectedDominatingSet_univ hG)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  · have hempty : { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = k } = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hC, _⟩ =>
        hG (isConnectedDominatingSet_connected hC)
    simp [connectedDomNumber, hempty]

/-! ## Shared helpers for block families and gadgets -/

theorem minDegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hreg : G.IsRegularOfDegree δ) :
    G.minDegree = δ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq (hreg v₀))
    (SimpleGraph.le_minDegree_of_forall_le_degree G δ fun v => (hreg v).ge)

theorem isRegularOfDegree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    {δ : ℕ} (e : G₁ ≃g G₂) (hreg : G₁.IsRegularOfDegree δ) :
    G₂.IsRegularOfDegree δ := fun w => by
  simpa [e.apply_symm_apply] using (e.degree_eq (e.symm w)).trans (hreg (e.symm w))

/-! ## Section 1 identity and Linial's conjecture -/

/-- **Section 1 identity** (`eq:lmax_gc`). For every connected finite simple graph `G` on `n ≥ 3`
vertices, `L_max(G) = n - γ_c(G)`. -/
theorem maxLeaves_eq_sub_connectedDomNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (hG : G.Connected) :
    maxLeaves G = Fintype.card V - connectedDomNumber G := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hTG, hT, hleaf⟩ := exists_spanning_tree_leafCount_eq_maxLeaves hG
    let C : Set V := { v : V | ¬ IsLeaf T v }
    have hCc_card : Cᶜ.ncard = leafCount T := by
      unfold leafCount
      rw [← Set.ncard_coe_finset]
      congr 1; ext v; simp [C]
    have hC_card : C.ncard = Fintype.card V - leafCount T := by
      have hadd := Set.ncard_add_ncard_compl C (Set.toFinite C)
      rw [Nat.card_eq_fintype_card, hCc_card] at hadd; omega
    have hC_nonempty : C.Nonempty := by
      by_contra hC_empty
      have hdeg1 : ∀ v : V, T.degree v = 1 := fun v =>
        (isLeaf_iff_degree_eq_one v).mp (by_contra fun hnl => hC_empty ⟨v, hnl⟩)
      have hsum := T.sum_degrees_eq_twice_card_edges
      simp_rw [hdeg1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
      have hedge := hT.card_edgeFinset
      omega
    have hT_pre : (T.induce C).Preconnected :=
      hT.connected.preconnected.induce_of_degree_eq_one fun v hv => by
        obtain ⟨_, _, hw_uniq⟩ : IsLeaf T v := by simpa [C] using hv
        intro w₁ hw₁ w₂ hw₂
        exact (hw_uniq w₁ hw₁).trans (hw_uniq w₂ hw₂).symm
    have hC_conn : (G.induce C).Connected :=
      have : Nonempty C := hC_nonempty.to_subtype
      SimpleGraph.Connected.mono (fun _ _ h => hTG h) ⟨hT_pre⟩
    have hC_dom : ∀ v : V, v ∈ C ∨ ∃ u ∈ C, G.Adj u v := fun v => by
      by_cases hv : v ∈ C
      · exact Or.inl hv
      · obtain ⟨u, huv, hv_uniq⟩ : IsLeaf T v := by simpa [C] using hv
        refine Or.inr ⟨u, ?_, hTG huv.symm⟩
        by_contra huC
        obtain ⟨_, _, hu_uniq⟩ : IsLeaf T u := by simpa [C] using huC
        have hlt : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
          have := Finset.card_le_two (a := v) (b := u); rw [Finset.card_univ]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        obtain ⟨p, hp⟩ := hT.connected.exists_isPath v w
        cases p with
        | nil => exact hw.1 rfl
        | @cons _ x _ h₁ q =>
          have hx : x = u := hv_uniq x h₁; subst hx
          have hq := (SimpleGraph.Walk.cons_isPath_iff h₁ q).mp hp
          cases q with
          | nil => exact hw.2 rfl
          | @cons _ y _ h₂ r =>
            have hy : y = v := (hu_uniq y h₂).trans (hu_uniq v huv.symm).symm; subst hy
            exact hq.2 (by simp)
    have hle_ncard := connectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩
    have hleaf_le := leafCount_le_card T
    omega
  · obtain ⟨C, hC, hC_card⟩ := exists_min_connectedDominatingSet hG
    obtain ⟨TC, hTC_le, hTC_tree⟩ := hC.1.exists_isTree_le
    choose f hf_mem hf_adj using fun v : ↑(Cᶜ) => (hC.2 v.1).resolve_left v.2
    let T : SimpleGraph V :=
      { Adj := fun x y =>
          (∃ (hx : x ∈ C) (hy : y ∈ C), TC.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
          (∃ (hx : x ∉ C), y = f ⟨x, hx⟩) ∨ (∃ (hy : y ∉ C), x = f ⟨y, hy⟩)
        symm := ⟨by
          rintro x y (⟨hx, hy, h⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
          · exact Or.inl ⟨hy, hx, h.symm⟩
          · exact Or.inr (Or.inr ⟨hx, rfl⟩)
          · exact Or.inr (Or.inl ⟨hy, rfl⟩)⟩
        loopless := ⟨by
          rintro x (⟨hx, _, h⟩ | ⟨hx, heq⟩ | ⟨hy, heq⟩)
          · exact TC.loopless.irrefl ⟨x, hx⟩ h
          · exact hx (heq ▸ hf_mem ⟨x, hx⟩)
          · exact hy (heq.symm ▸ hf_mem ⟨x, hy⟩)⟩ }
    have hTG : T ≤ G := by
      rintro x y (⟨_, _, h⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact hTC_le h
      · exact (hf_adj ⟨x, hx⟩).symm
      · exact hf_adj ⟨y, hy⟩
    have hT_conn : T.Connected := by
      have : Nonempty V := hG.nonempty
      have hreach_C : ∀ w : V, ∃ (c : V) (hc : c ∈ C), T.Reachable w c := fun w => by
        by_cases hw : w ∈ C
        · exact ⟨w, hw, .refl w⟩
        · exact ⟨f ⟨w, hw⟩, hf_mem ⟨w, hw⟩, SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hw, rfl⟩))⟩
      exact ⟨fun u v => by
        obtain ⟨cu, hcu, hu⟩ := hreach_C u
        obtain ⟨cv, hcv, hv⟩ := hreach_C v
        let hhom : TC →g T := ⟨Subtype.val, fun h => Or.inl ⟨_, _, h⟩⟩
        exact hu.trans (((hTC_tree.connected ⟨cu, hcu⟩ ⟨cv, hcv⟩).map hhom).trans hv.symm)⟩
    let E1 : Finset (Sym2 V) := TC.edgeFinset.map (Function.Embedding.subtype (· ∈ C)).sym2Map
    let g : ↑(Cᶜ) ↪ Sym2 V :=
      ⟨fun v => s(v.1, f v), by
        rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Subtype.ext h1
        · exact absurd (by dsimp at h1; rw [h1]; exact hf_mem ⟨v₂, hv₂⟩) hv₁⟩
    let E2 : Finset (Sym2 V) := Finset.univ.map g
    have hdisj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e he1 he2 => by
      simp only [E1, E2, Finset.mem_map, SimpleGraph.mem_edgeFinset,
        Function.Embedding.sym2Map_apply, Finset.mem_univ, true_and] at he1 he2
      obtain ⟨e', _, rfl⟩ := he1; obtain ⟨⟨v, hv⟩, heq⟩ := he2
      induction e' using Sym2.ind with | _ a b =>
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv (by rw [show v = a.1 from h1]; exact a.2)
        · exact hv (by rw [show v = b.1 from h1]; exact b.2)
    have hE_eq : T.edgeFinset = E1 ∪ E2 := by
      ext e; induction e using Sym2.ind with | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
          E1, E2, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.sym2Map_apply]
        constructor
        · rintro (⟨hx, hy, h⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
          · exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), h, by simp⟩
          · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
          · exact Or.inr ⟨⟨y, hy⟩, Sym2.eq_swap⟩
        · rintro (⟨e', he', heq⟩ | ⟨⟨v, hv⟩, heq⟩)
          · induction e' using Sym2.ind with | _ a b =>
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨a.2, b.2, he'⟩
              · exact Or.inl ⟨b.2, a.2, he'.symm⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨hv, rfl⟩)
            · exact Or.inr (Or.inr ⟨hv, rfl⟩)
    have hE_card : T.edgeFinset.card = TC.edgeFinset.card + Fintype.card ↑(Cᶜ) := by
      rw [hE_eq, Finset.card_union_of_disjoint hdisj]; simp [E1, E2]
    have hT_tree : T.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT_conn, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hE_card, add_assoc, add_comm (Fintype.card ↑(Cᶜ)) 1, ← add_assoc,
        hTC_tree.card_edgeFinset, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard,
        Set.ncard_add_ncard_compl C, Nat.card_eq_fintype_card]⟩
    have hCc_le : Cᶜ.ncard ≤ leafCount T := by
      unfold leafCount; rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨f ⟨v, hv⟩, Or.inr (Or.inl ⟨hv, rfl⟩), fun u hu => by
        rcases hu with ⟨hvC, _, _⟩ | ⟨_, rfl⟩ | ⟨hu, hvu⟩
        · exact absurd hvC hv
        · rfl
        · exact absurd (hvu ▸ hf_mem ⟨u, hu⟩) hv⟩
    have hadd := Set.ncard_add_ncard_compl C (Set.toFinite C)
    rw [Nat.card_eq_fintype_card] at hadd
    exact (by omega : Fintype.card V - connectedDomNumber G ≤ Cᶜ.ncard).trans
      (hCc_le.trans (leafCount_le_maxLeaves hTG hT_tree))

open Classical in
theorem realizesBlockParams_of_iso {V : Type*} [Fintype V] {δ b m L : ℕ}
    (hb_pos : 1 ≤ b) (hb : b ≤ m) (hL : 2 ≤ L) (hm : 2 ≤ m)
    {G₀ : SimpleGraph V} {G : SimpleGraph (Fin (L * m))}
    (e : G₀ ≃g G) (hconn : G₀.Connected) (hmin : G₀.minDegree = δ)
    (hcd : connectedDomNumber G₀ = b * L - 2) :
    RealizesBlockParams δ b m L G := by
  have hG_conn : G.Connected := e.connected_iff.mp hconn
  have hG_min : G.minDegree = δ := e.minDegree_eq.symm.trans hmin
  have hG_cd : connectedDomNumber G = b * L - 2 :=
    (connectedDomNumber_eq_of_iso e.symm).trans hcd
  have hmax := maxLeaves_eq_sub_connectedDomNumber G
    (by rw [Fintype.card_fin]; nlinarith) hG_conn
  rw [Fintype.card_fin, hG_cd] at hmax
  have hle1 : b * L - 2 ≤ L * m := (Nat.sub_le _ _).trans (by rw [mul_comm L m]; exact Nat.mul_le_mul_right L hb)
  have hle2 : 2 ≤ b * L := by nlinarith
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  refine ⟨hG_conn, hG_min, hG_cd, ?_⟩
  rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
  push_cast; field_simp; ring

open Classical in
/-- `l(n, δ)` is attained as a minimum over connected `n`-vertex graphs of minimum degree `≥ δ`. -/
theorem linialMaxLeaf_le_maxLeaves {V : Type*} [Fintype V] {n δ : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V) (hG : G.Connected)
    (hdeg : δ ≤ G.minDegree) :
    linialMaxLeaf n δ ≤ maxLeaves G := by
  let e := G.overFinIso hcard
  have hdeg' : δ ≤ (G.overFin hcard).minDegree := by convert e.minDegree_eq ▸ hdeg
  have hle : linialMaxLeaf n δ ≤ maxLeaves (G.overFin hcard) := by
    unfold linialMaxLeaf
    exact csSup_le' fun m hm => hm (G.overFin hcard) (e.connected_iff.mp hG) hdeg'
  exact hle.trans_eq (maxLeaves_eq_of_iso e).symm

private lemma minDegree_completeGraph (n : ℕ)
    [d : DecidableRel (SimpleGraph.completeGraph (Fin n)).Adj] :
    (SimpleGraph.completeGraph (Fin n)).minDegree = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    exact minDegree_eq_of_isRegularOfDegree fun v => by
      have h := SimpleGraph.complete_graph_degree (V := Fin (m + 1)) v
      simp only [Fintype.card_fin, Nat.add_sub_cancel] at h ⊢
      convert h

open Classical in
theorem exists_graph_maxLeaves_eq_linialMaxLeaf {n δ : ℕ} (hδ : δ < n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ δ ≤ G.minDegree ∧ maxLeaves G = linialMaxLeaf n δ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let K : SimpleGraph (Fin n) := SimpleGraph.completeGraph (Fin n)
  have hK_deg : δ ≤ @SimpleGraph.minDegree (Fin n) K _ (fun _ _ => Classical.propDecidable _) := by
    dsimp only [K]; rw [minDegree_completeGraph n (d := fun _ _ => Classical.propDecidable _)]; omega
  obtain ⟨G, hG_conn, hG_deg, hG_eq⟩ :=
    Nat.sInf_mem (⟨maxLeaves K, K, SimpleGraph.connected_top, hK_deg, rfl⟩ :
      { k : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ δ ≤ G.minDegree ∧ maxLeaves G = k }.Nonempty)
  refine ⟨G, hG_conn, hG_deg, le_antisymm ?_
    (linialMaxLeaf_le_maxLeaves (Fintype.card_fin n) G hG_conn hG_deg)⟩
  rw [hG_eq]
  exact le_csSup ⟨maxLeaves K, fun m hm => hm K SimpleGraph.connected_top hK_deg⟩
    fun H hH_conn hH_deg => Nat.sInf_le ⟨H, hH_conn, hH_deg, rfl⟩

open Classical in
/-- **Section 1 equivalence** (`prop:linial_equiv`). For `δ ≥ 3`, Linial's conjecture at `δ`
holds iff there exists `c : ℝ` such that `γ_c(G) ≤ (3 / (δ + 1)) * n - c` for every connected
`n`-vertex graph (`n > δ`) of minimum degree at least `δ`. -/
theorem linialConjectureFor_iff_connectedDomNumber (δ : ℕ) (hδ : 3 ≤ δ) :
    LinialConjectureFor δ ↔
      ∃ c : ℝ, ∀ n : ℕ, δ < n → ∀ G : SimpleGraph (Fin n), G.Connected → δ ≤ G.minDegree →
        (connectedDomNumber G : ℝ) ≤ 3 / ((δ : ℝ) + 1) * (n : ℝ) - c := by
  have hfrac : ((δ : ℝ) - 2) / ((δ : ℝ) + 1) = 1 - 3 / ((δ : ℝ) + 1) := by
    have hne : (δ : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n hn G hG_conn hG_deg => ?_⟩
    have hle_n : connectedDomNumber G ≤ n := by simpa using connectedDomNumber_le_card (G := G)
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by simpa using (by omega : 3 ≤ n)) hG_conn
    rw [Fintype.card_fin] at hmax
    have hlin := hc n hn
    have hlin_le : (linialMaxLeaf n δ : ℝ) ≤ (maxLeaves G : ℝ) :=
      Nat.cast_le.mpr (linialMaxLeaf_le_maxLeaves (Fintype.card_fin n) G hG_conn hG_deg)
    have hmax_cast : (maxLeaves G : ℝ) = (n : ℝ) - (connectedDomNumber G : ℝ) := by
      rw [hmax, Nat.cast_sub hle_n]
    rw [hfrac, sub_mul, one_mul] at hlin; linarith
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n hn => ?_⟩
    obtain ⟨G, hG_conn, hG_deg, hG_eq⟩ := exists_graph_maxLeaves_eq_linialMaxLeaf hn
    have hle_n : connectedDomNumber G ≤ n := by simpa using connectedDomNumber_le_card (G := G)
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by simpa using (by omega : 3 ≤ n)) hG_conn
    rw [Fintype.card_fin] at hmax
    have hcd := hc n hn G hG_conn hG_deg
    have hlin_cast : (linialMaxLeaf n δ : ℝ) = (n : ℝ) - (connectedDomNumber G : ℝ) := by
      rw [← hG_eq, hmax, Nat.cast_sub hle_n]
    rw [hfrac, sub_mul, one_mul]; linarith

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
  intro hconj; have _ := hb
  obtain ⟨c, hc⟩ := (linialConjectureFor_iff_connectedDomNumber δ hδ).mp hconj
  let α : ℝ := (b : ℝ) / (m : ℝ) - 3 / ((δ : ℝ) + 1)
  have hαm : 0 < α * (m : ℝ) := mul_pos (sub_pos.mpr hslope) (Nat.cast_pos.mpr hm)
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 - c) / (α * (m : ℝ)))
  obtain ⟨L, hNL, _, G, hG_conn, hG_deg, hG_cd⟩ := hfam (max N (δ + 1))
  have hδ_lt_Lm : δ < L * m := by
    have := Nat.le_mul_of_pos_right L hm
    have := le_trans (le_max_right N (δ + 1)) hNL; omega
  have hcd_upper := hc (L * m) hδ_lt_Lm G hG_conn hG_deg
  have hcd_lower : (b : ℝ) * (L : ℝ) - 2 ≤ (connectedDomNumber G : ℝ) := by
    have h : ((b * L : ℕ) : ℝ) ≤ ((connectedDomNumber G + 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at h; linarith
  have hmul : 2 - c < α * (m : ℝ) * (L : ℝ) := by
    have hL_gt := hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left N (δ + 1)) hNL))
    rwa [div_lt_iff₀ hαm, mul_comm (L : ℝ)] at hL_gt
  have hid : α * (m : ℝ) * (L : ℝ) =
      (b : ℝ) * (L : ℝ) - 3 / ((δ : ℝ) + 1) * ((L * m : ℕ) : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    dsimp [α]; push_cast; field_simp
  linarith

/-! ## Concrete baseline values (for Challenge compared theorems) -/

theorem connectedDomNumber_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    connectedDomNumber (SimpleGraph.completeGraph (Fin n)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (one_le_connectedDomNumber SimpleGraph.connected_top)
  let v0 : Fin n := ⟨0, hn⟩
  have hC : IsConnectedDominatingSet (SimpleGraph.completeGraph (Fin n)) ({v0} : Set (Fin n)) :=
    ⟨by rw [SimpleGraph.induce_singleton_eq_top]; exact SimpleGraph.connected_top,
     fun v => if hv : v = v0 then Or.inl hv else Or.inr ⟨v0, rfl, Ne.symm hv⟩⟩
  exact (connectedDomNumber_le_ncard hC).trans_eq (Set.ncard_singleton v0)

theorem maxLeaves_completeGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.completeGraph (Fin n)) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [maxLeaves_eq_sub_connectedDomNumber _ (by simpa using hn) SimpleGraph.connected_top,
    Fintype.card_fin, connectedDomNumber_completeGraph n (by omega)]

theorem connectedDomNumber_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    connectedDomNumber (SimpleGraph.cycleGraph n) = n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 2 = m + 1 by omega]
  let G := SimpleGraph.cycleGraph (m + 3)
  refine le_antisymm ?_ ?_
  · let C : Set (Fin (m + 3)) := { v : Fin (m + 3) | v.val ≤ m }
    have hC_card : C.ncard = m + 1 := by
      have hC_eq : C = Fin.castLE (by omega : m + 1 ≤ m + 3) '' Set.univ := by
        ext v; simp only [C, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and,
          Fin.ext_iff, Fin.val_castLE]
        exact ⟨fun hv => ⟨⟨v.val, by omega⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ Nat.lt_succ_iff.mp i.isLt⟩
      rw [hC_eq, Set.ncard_image_of_injective Set.univ (Fin.castLE_injective _),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h0 : (⟨0, by omega⟩ : Fin (m + 3)) ∈ C := by simp [C]
    have hreach0 : ∀ k (hk : k ≤ m),
        (G.induce C).Reachable ⟨⟨0, by omega⟩, h0⟩ ⟨⟨k, by omega⟩, hk⟩ := by
      intro k; induction k with
      | zero => intro _; exact .refl _
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩
        rw [SimpleGraph.cycleGraph_adj]; right
        have hsucc : (⟨k + 1, by omega⟩ : Fin (m + 3)) = ⟨k, by omega⟩ + 1 := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
            Nat.mod_eq_of_lt (by omega : k + 1 < m + 3)]
        rw [hsucc, add_sub_cancel_left]
    have hC_conn : (G.induce C).Connected :=
      have : Nonempty C := ⟨⟨⟨0, by omega⟩, h0⟩⟩
      ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => (hreach0 u.val hu).symm.trans (hreach0 v.val hv)⟩
    have hC_dom : ∀ v : Fin (m + 3), v ∈ C ∨ ∃ u ∈ C, G.Adj u v := fun v => by
      by_cases hv : v.val ≤ m
      · exact Or.inl hv
      · rcases (by omega : v.val = m + 1 ∨ v.val = m + 2) with hv1 | hv2
        · refine Or.inr ⟨⟨m, by omega⟩, by simp [C], ?_⟩
          change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj ⟨m, by omega⟩ v
          rw [SimpleGraph.cycleGraph_adj]; right
          have hv_eq : v = ⟨m, by omega⟩ + 1 := by
            ext; simp [hv1, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
              Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)]
          rw [hv_eq, add_sub_cancel_left]
        · refine Or.inr ⟨⟨0, by omega⟩, by simp [C], ?_⟩
          change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj ⟨0, by omega⟩ v
          rw [SimpleGraph.cycleGraph_adj]; left
          have hv_eq : v + 1 = ⟨0, by omega⟩ := by
            ext; simp [hv2, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
          rw [← hv_eq, add_sub_cancel_left]
    exact (connectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩).trans_eq hC_card
  · obtain ⟨C, hC, hC_card⟩ :=
      exists_min_connectedDominatingSet (SimpleGraph.connected_cycleGraph_add_one (n := m + 2))
    rw [← hC_card]; classical
    let S : Finset (Fin (m + 3)) := C.toFinset
    have hS_card : S.card = C.ncard := by rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
    let H := G.induce C
    have hH_edges : S.card ≤ H.edgeFinset.card + 1 := by
      have hle := hC.1.card_vert_le_card_edgeSet_add_one
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        Set.fintypeCard_eq_ncard, ← hS_card] at hle
    have hsum_in : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 2 * H.edgeFinset.card := by
      rw [← H.sum_degrees_eq_twice_card_edges]
      refine (Finset.sum_bij (fun (u : C) _ => u.1) (fun u _ => Set.mem_toFinset.mpr u.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, Set.mem_toFinset.mp hv⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => ?_)).symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map (Function.Embedding.subtype (· ∈ C)),
        SimpleGraph.map_neighborFinset_induce]
    have hsum_tot : ∑ u ∈ S, (G.neighborFinset u).card ≤ 2 * S.card := by
      calc ∑ u ∈ S, (G.neighborFinset u).card
        _ ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum fun u _ => by
            refine (Finset.card_le_card (t := {u - 1, u + 1}) fun w hw => ?_).trans Finset.card_le_two
            rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_neighborSet,
              show G = SimpleGraph.cycleGraph (m + 1 + 2) from rfl,
              SimpleGraph.cycleGraph_neighborSet] at hw
            simpa using hw
        _ = 2 * S.card := by simp [Finset.sum_const, mul_comm]
    have hsum_split : ∑ u ∈ S, (G.neighborFinset u).card =
        (∑ u ∈ S, (G.neighborFinset u \ S).card) + ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (Finset.card_sdiff_add_card_inter _ _).symm
    have hcompl_sub : Sᶜ ⊆ S.biUnion (fun u => G.neighborFinset u \ S) := fun v hv => by
      rw [Finset.mem_compl, Set.mem_toFinset] at hv
      obtain ⟨u, huC, hadj⟩ := (hC.2 v).resolve_left hv
      exact Finset.mem_biUnion.mpr ⟨u, Set.mem_toFinset.mpr huC,
        Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr hadj, by simp [S, hv]⟩⟩
    have hcompl_le : Sᶜ.card ≤ 2 :=
      (Finset.card_le_card hcompl_sub).trans (Finset.card_biUnion_le.trans (by omega))
    have hcompl_card : Sᶜ.card = (m + 3) - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    omega

theorem maxLeaves_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.cycleGraph n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [maxLeaves_eq_sub_connectedDomNumber _ (by simp [hn])
    (SimpleGraph.connected_cycleGraph_add_one (n := m + 2)),
    Fintype.card_fin, connectedDomNumber_cycleGraph (m + 3) hn]; omega

theorem linialMaxLeaf_four_three : linialMaxLeaf 4 3 = 3 := by
  classical
  have : Nonempty (Fin 4) := ⟨0⟩
  let K : SimpleGraph (Fin 4) := SimpleGraph.completeGraph (Fin 4)
  have hK_deg : 3 ≤ @SimpleGraph.minDegree (Fin 4) K _ (fun _ _ => Classical.propDecidable _) := by
    dsimp only [K]; rw [minDegree_completeGraph 4 (d := fun _ _ => Classical.propDecidable _)]
  refine le_antisymm
    ((linialMaxLeaf_le_maxLeaves (Fintype.card_fin 4) K SimpleGraph.connected_top hK_deg).trans_eq
      (maxLeaves_completeGraph 4 (by omega))) ?_
  refine le_csSup ⟨3, fun m hm =>
    (hm K SimpleGraph.connected_top hK_deg).trans_eq (maxLeaves_completeGraph 4 (by omega))⟩
    fun G _ hdeg => ?_
  have huniv : ∀ v : Fin 4, G.IsUniversal v := fun v => by
    rw [← G.degree_eq_card_sub_one v, Fintype.card_fin]
    have := hdeg.trans (G.minDegree_le_degree v)
    have := (G.degree_lt_card_verts v).trans_eq (Fintype.card_fin 4); omega
  have hG_top : G = K := by ext u v; exact ⟨fun h => h.ne, fun hne => huniv u hne⟩
  rw [hG_top, maxLeaves_completeGraph 4 (by omega)]

theorem w0_twelve : w0 12 = 5 := by
  unfold w0
  rw [show 4 * ((12 : ℕ) : ℝ) + 1 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem wReg_nineteen : wReg 19 = 7 := by
  have hw0 : w0 19 = 6 := by
    unfold w0; rw [Nat.ceil_eq_iff (by norm_num : (6 : ℕ) ≠ 0)]
    have h7 : (7 : ℝ) < Real.sqrt (4 * ((19 : ℕ) : ℝ) + 1) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h9 : Real.sqrt (4 * ((19 : ℕ) : ℝ) + 1) ≤ 9 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num at h7 h9 ⊢; constructor <;> linarith
  have hodd : ¬ Even (19 * (19 + 6)) := by decide
  simp [wReg, hw0, hodd]

end LinialCounterexamples
