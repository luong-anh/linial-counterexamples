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
  constructor
  · rintro ⟨w, hw, hw_uniq⟩
    refine ⟨e w, e.map_adj_iff.mpr hw, fun w' hw' ↦ ?_⟩
    have hw1 : T₁.Adj v (e.symm w') := e.map_adj_iff.mp (by rw [RelIso.apply_symm_apply]; exact hw')
    have h := hw_uniq (e.symm w') hw1
    have h' := congrArg e h
    rwa [RelIso.apply_symm_apply] at h'
  · rintro ⟨w', hw', hw'_uniq⟩
    refine ⟨e.symm w', e.map_adj_iff.mp (by rw [RelIso.apply_symm_apply]; exact hw'), fun u hu ↦ ?_⟩
    have h := hw'_uniq (e u) (e.map_adj_iff.mpr hu)
    exact e.injective (by rw [h, RelIso.apply_symm_apply])

private lemma leafCount_le_card {V : Type*} [Fintype V] (T : SimpleGraph V) :
    leafCount T ≤ Fintype.card V := by
  classical
  unfold leafCount
  exact (Finset.card_filter_le Finset.univ (IsLeaf T)).trans (by simp)

private lemma bddAbove_leafCount_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨T, _, _, rfl⟩
  exact leafCount_le_card T

theorem isLeaf_iff_degree_eq_one {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (v : V) :
    IsLeaf T v ↔ T.degree v = 1 :=
  T.degree_eq_one_iff_existsUnique_adj.symm

theorem leafCount_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (e : T₁ ≃g T₂) :
    leafCount T₁ = leafCount T₂ := by
  unfold leafCount
  refine Finset.card_bij (fun v _ ↦ e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (isLeaf_map_iff e v).mp hv
  · intro v₁ _ v₂ _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, ?_, RelIso.apply_symm_apply e w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (isLeaf_map_iff e (e.symm w)).mpr (by simpa using hw)

private lemma maxLeaves_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    maxLeaves G₁ ≤ maxLeaves G₂ := by
  refine csSup_le' ?_
  rintro k ⟨T₁, hle, hT₁, rfl⟩
  let T₂ : SimpleGraph W := T₁.comap e.symm
  have eT : T₂ ≃g T₁ := SimpleGraph.Iso.comap e.symm.toEquiv T₁
  have hle₂ : T₂ ≤ G₂ := fun _ _ h ↦ e.symm.map_adj_iff.mp (hle h)
  have hT₂ : T₂.IsTree := eT.isTree_iff.mpr hT₁
  have hleaf : leafCount T₂ = leafCount T₁ := leafCount_eq_of_iso eT
  exact hleaf ▸ le_csSup (bddAbove_leafCount_set G₂) ⟨T₂, hle₂, hT₂, rfl⟩

theorem maxLeaves_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    maxLeaves G₁ = maxLeaves G₂ :=
  le_antisymm (maxLeaves_le_of_iso e) (maxLeaves_le_of_iso e.symm)

theorem isConnectedDominatingSet_iff_of_iso {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) (C : Set V) :
    IsConnectedDominatingSet G₁ C ↔ IsConnectedDominatingSet G₂ (e '' C) := by
  have hbij : Set.BijOn e C (e '' C) :=
    ⟨Set.mapsTo_image e C, e.injective.injOn, Set.surjOn_image e C⟩
  have hconn : (G₁.induce C).Connected ↔ (G₂.induce (e '' C)).Connected :=
    (e.induce hbij).connected_iff
  refine and_congr hconn ⟨fun hdom w ↦ ?_, fun hdom v ↦ ?_⟩
  · rcases hdom (e.symm w) with hv | ⟨u, hu, hadj⟩
    · exact Or.inl ⟨e.symm w, hv, RelIso.apply_symm_apply e w⟩
    · refine Or.inr ⟨e u, Set.mem_image_of_mem e hu, ?_⟩
      simpa using e.map_adj_iff.mpr hadj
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
  ⟨(G.induceUnivIso).connected_iff.mpr hG, fun v ↦ Or.inl (Set.mem_univ v)⟩

private lemma isConnectedDominatingSet_connected {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hC : IsConnectedDominatingSet G C) : G.Connected := by
  obtain ⟨c0, _⟩ := hC.1.nonempty
  have : Nonempty V := ⟨c0⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreachC : ∀ w : V, ∃ c : C, G.Reachable w c.1 := by
    intro w
    rcases hC.2 w with hw | ⟨c, hc, hadj⟩
    · exact ⟨⟨w, hw⟩, SimpleGraph.Reachable.refl w⟩
    · exact ⟨⟨c, hc⟩, hadj.symm.reachable⟩
  obtain ⟨cu, huc⟩ := hreachC u
  obtain ⟨cv, hvc⟩ := hreachC v
  have hmid : G.Reachable cu.1 cv.1 :=
    (hC.1 cu cv).map (SimpleGraph.Embedding.induce C).toHom
  exact huc.trans (hmid.trans hvc.symm)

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
  rw [← hcard]
  exact (Set.ncard_pos (Set.toFinite C)).mpr ⟨c, hc⟩

theorem connectedDomNumber_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} :
    connectedDomNumber G ≤ Fintype.card V := by
  by_cases hG : G.Connected
  · calc connectedDomNumber G
      _ ≤ (Set.univ : Set V).ncard := connectedDomNumber_le_ncard (isConnectedDominatingSet_univ hG)
      _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  · have hempty : { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = k } = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro C hC _
      exact hG (isConnectedDominatingSet_connected hC)
    simp [connectedDomNumber, hempty]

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
      congr 1
      ext v
      simp [C]
    have hC_card : C.ncard = Fintype.card V - leafCount T := by
      have hadd := Set.ncard_add_ncard_compl C (Set.toFinite C)
      rw [Nat.card_eq_fintype_card, hCc_card] at hadd
      omega
    have hC_nonempty : C.Nonempty := by
      by_contra hC_empty
      rw [Set.not_nonempty_iff_eq_empty] at hC_empty
      have hdeg1 : ∀ v : V, T.degree v = 1 := fun v ↦ by
        rw [← isLeaf_iff_degree_eq_one]
        by_contra hnl
        have hv : v ∈ C := hnl
        rw [hC_empty] at hv
        exact hv
      have hsum := T.sum_degrees_eq_twice_card_edges
      simp_rw [hdeg1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
      have hedge := hT.card_edgeFinset
      omega
    have hT_pre : (T.induce C).Preconnected := by
      refine hT.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ ?_
      have hv_leaf : IsLeaf T v := by simpa [C] using hv
      obtain ⟨w₀, _, hw_uniq⟩ := hv_leaf
      intro w₁ hw₁ w₂ hw₂
      rw [T.mem_neighborSet] at hw₁ hw₂
      exact (hw_uniq w₁ hw₁).trans (hw_uniq w₂ hw₂).symm
    have hC_conn : (G.induce C).Connected := by
      have : Nonempty C := hC_nonempty.to_subtype
      exact SimpleGraph.Connected.mono (fun _ _ h ↦ hTG h) ⟨hT_pre⟩
    have hC_dom : ∀ v : V, v ∈ C ∨ ∃ u ∈ C, G.Adj u v := by
      intro v
      by_cases hv : v ∈ C
      · exact Or.inl hv
      · have hv_leaf : IsLeaf T v := by simpa [C] using hv
        obtain ⟨u, huv, hv_uniq⟩ := hv_leaf
        refine Or.inr ⟨u, ?_, hTG huv.symm⟩
        by_contra huC
        have hu_leaf : IsLeaf T u := by simpa [C] using huC
        obtain ⟨_, _, hu_uniq⟩ := hu_leaf
        have hpair_lt : ({v, u} : Finset V).card < (Finset.univ : Finset V).card := by
          have hle2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ]
          omega
        obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        obtain ⟨hwv, hwu⟩ := hw_not
        obtain ⟨p, hp⟩ := hT.connected.exists_isPath v w
        cases p with
        | nil => exact hwv rfl
        | @cons _ x _ h₁ q =>
          have hx : x = u := hv_uniq x h₁
          subst hx
          have hq := (SimpleGraph.Walk.cons_isPath_iff h₁ q).mp hp
          cases q with
          | nil => exact hwu rfl
          | @cons _ y _ h₂ r =>
            have hy : y = v := (hu_uniq y h₂).trans (hu_uniq v huv.symm).symm
            subst hy
            exact hq.2 (by simp)
    have hC_cds : IsConnectedDominatingSet G C := ⟨hC_conn, hC_dom⟩
    have hle_ncard : connectedDomNumber G ≤ C.ncard := connectedDomNumber_le_ncard hC_cds
    have hleaf_le : leafCount T ≤ Fintype.card V := leafCount_le_card T
    rw [← hleaf]
    omega
  · obtain ⟨C, hC, hC_card⟩ := exists_min_connectedDominatingSet hG
    obtain ⟨TC, hTC_le, hTC_tree⟩ := hC.1.exists_isTree_le
    have hdom : ∀ v : ↑(Cᶜ), ∃ u ∈ C, G.Adj u v.1 := fun v ↦ (hC.2 v.1).resolve_left v.2
    choose f hf_mem hf_adj using hdom
    let T : SimpleGraph V :=
      { Adj := fun x y ↦
          (∃ (hx : x ∈ C) (hy : y ∈ C), TC.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
          (∃ (hx : x ∉ C), y = f ⟨x, hx⟩) ∨
          (∃ (hy : y ∉ C), x = f ⟨y, hy⟩)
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
      rintro x y (⟨hx, hy, h⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact hTC_le h
      · exact (hf_adj ⟨x, hx⟩).symm
      · exact hf_adj ⟨y, hy⟩
    have hT_conn : T.Connected := by
      have : Nonempty V := hG.nonempty
      refine ⟨fun u v ↦ ?_⟩
      have hreach_C : ∀ w : V, ∃ (c : V) (hc : c ∈ C), T.Reachable w c := by
        intro w
        by_cases hw : w ∈ C
        · exact ⟨w, hw, SimpleGraph.Reachable.refl w⟩
        · exact ⟨f ⟨w, hw⟩, hf_mem ⟨w, hw⟩, SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hw, rfl⟩))⟩
      obtain ⟨cu, hcu, hu_reach⟩ := hreach_C u
      obtain ⟨cv, hcv, hv_reach⟩ := hreach_C v
      let hhom : TC →g T := ⟨Subtype.val, fun {a b} hab ↦ Or.inl ⟨a.2, b.2, hab⟩⟩
      have hmid : T.Reachable cu cv := (hTC_tree.connected ⟨cu, hcu⟩ ⟨cv, hcv⟩).map hhom
      exact hu_reach.trans (hmid.trans hv_reach.symm)
    let E1 : Finset (Sym2 V) := TC.edgeFinset.map (Function.Embedding.subtype (· ∈ C)).sym2Map
    let g : ↑(Cᶜ) ↪ Sym2 V :=
      { toFun := fun v ↦ s(v.1, f v)
        inj' := by
          rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
          rw [Sym2.eq_iff] at heq
          dsimp at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Subtype.ext h1
          · exact absurd (h1 ▸ hf_mem ⟨v₂, hv₂⟩) hv₁ }
    let E2 : Finset (Sym2 V) := Finset.univ.map g
    have hdisj : Disjoint E1 E2 := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [E1, Finset.mem_map, SimpleGraph.mem_edgeFinset,
        Function.Embedding.sym2Map_apply] at he1
      simp only [E2, Finset.mem_map, Finset.mem_univ, true_and] at he2
      obtain ⟨e', _, rfl⟩ := he1
      obtain ⟨⟨v, hv⟩, heq⟩ := he2
      induction e' using Sym2.ind with
      | _ a b =>
        change s(v, f ⟨v, hv⟩) = s(a.1, b.1) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hv (h1 ▸ a.2)
        · exact hv (h1 ▸ b.2)
    have hE_eq : T.edgeFinset = E1 ∪ E2 := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
          E1, E2, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.sym2Map_apply]
        constructor
        · rintro (⟨hx, hy, h⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
          · exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), h, by simp⟩
          · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
          · exact Or.inr ⟨⟨y, hy⟩, Sym2.eq_swap⟩
        · rintro (⟨e', he', heq⟩ | ⟨⟨v, hv⟩, heq⟩)
          · induction e' using Sym2.ind with
            | _ a b =>
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨hx, hy⟩ | ⟨hy, hx⟩
              · rw [← hx, ← hy]
                exact Or.inl ⟨a.2, b.2, he'⟩
              · rw [← hx, ← hy]
                exact Or.inl ⟨b.2, a.2, he'.symm⟩
          · change s(v, f ⟨v, hv⟩) = s(x, y) at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hvx, hfy⟩ | ⟨hvy, hfx⟩
            · rw [← hvx, ← hfy]; exact Or.inr (Or.inl ⟨hv, rfl⟩)
            · rw [← hvy, ← hfx]; exact Or.inr (Or.inr ⟨hv, rfl⟩)
    have hE_card : T.edgeFinset.card = TC.edgeFinset.card + Fintype.card ↑(Cᶜ) := by
      rw [hE_eq, Finset.card_union_of_disjoint hdisj]
      simp [E1, E2]
    have hT_card : Nat.card T.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hE_card, add_assoc, add_comm (Fintype.card ↑(Cᶜ)) 1, ← add_assoc,
        hTC_tree.card_edgeFinset, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard,
        Set.ncard_add_ncard_compl C, Nat.card_eq_fintype_card]
    have hT_tree : T.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT_conn, hT_card⟩
    have hleaf_compl : ∀ v ∉ C, IsLeaf T v := by
      intro v hv
      refine ⟨f ⟨v, hv⟩, Or.inr (Or.inl ⟨hv, rfl⟩), ?_⟩
      rintro u (⟨hvC, _, _⟩ | ⟨_, rfl⟩ | ⟨hu, hvu⟩)
      · exact absurd hvC hv
      · rfl
      · exact absurd (hvu ▸ hf_mem ⟨u, hu⟩) hv
    have hCc_le : Cᶜ.ncard ≤ leafCount T := by
      unfold leafCount
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hleaf_compl v hv
    have hCc_eq : Fintype.card V - C.ncard = Cᶜ.ncard := by
      have hadd := Set.ncard_add_ncard_compl C (Set.toFinite C)
      rw [Nat.card_eq_fintype_card] at hadd
      omega
    calc Fintype.card V - connectedDomNumber G
      _ = Fintype.card V - C.ncard := by rw [hC_card]
      _ = Cᶜ.ncard := hCc_eq
      _ ≤ leafCount T := hCc_le
      _ ≤ maxLeaves G := leafCount_le_maxLeaves hTG hT_tree

open Classical in
/-- `l(n, δ)` is attained as a minimum over connected `n`-vertex graphs of minimum degree `≥ δ`. -/
theorem linialMaxLeaf_le_maxLeaves {V : Type*} [Fintype V] {n δ : ℕ}
    (hcard : Fintype.card V = n) (G : SimpleGraph V) (hG : G.Connected)
    (hdeg : δ ≤ G.minDegree) :
    linialMaxLeaf n δ ≤ maxLeaves G := by
  let e := G.overFinIso hcard
  have hconn' : (G.overFin hcard).Connected := e.connected_iff.mp hG
  have hdeg' : δ ≤ (G.overFin hcard).minDegree := by
    have heq := e.minDegree_eq
    convert heq ▸ hdeg
  have hle : linialMaxLeaf n δ ≤ maxLeaves (G.overFin hcard) := by
    unfold linialMaxLeaf
    exact csSup_le' fun m hm ↦ hm (G.overFin hcard) hconn' hdeg'
  exact hle.trans_eq (maxLeaves_eq_of_iso e).symm

private lemma minDegree_completeGraph (n : ℕ)
    [d : DecidableRel (SimpleGraph.completeGraph (Fin n)).Adj] :
    (SimpleGraph.completeGraph (Fin n)).minDegree = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    have hdeg : ∀ v : Fin (m + 1), (SimpleGraph.completeGraph (Fin (m + 1))).degree v = m := by
      intro v
      have huniv : (SimpleGraph.completeGraph (Fin (m + 1))).IsUniversal v := fun _ hne ↦ hne
      have h := ((SimpleGraph.completeGraph (Fin (m + 1))).degree_eq_card_sub_one v).mpr huniv
      simpa using h
    refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v ↦ (hdeg v).ge)
    exact ((SimpleGraph.completeGraph (Fin (m + 1))).minDegree_le_degree 0).trans_eq (hdeg 0)

open Classical in
theorem exists_graph_maxLeaves_eq_linialMaxLeaf {n δ : ℕ} (hδ : δ < n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ δ ≤ G.minDegree ∧ maxLeaves G = linialMaxLeaf n δ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let K : SimpleGraph (Fin n) := SimpleGraph.completeGraph (Fin n)
  have hK_conn : K.Connected := SimpleGraph.connected_top
  have hK_deg : δ ≤ @SimpleGraph.minDegree (Fin n) K _ (fun _ _ ↦ Classical.propDecidable _) := by
    dsimp only [K]
    rw [minDegree_completeGraph n (d := fun _ _ ↦ Classical.propDecidable _)]
    omega
  let A : Set ℕ := { k : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ δ ≤ G.minDegree ∧ maxLeaves G = k }
  have hA_ne : A.Nonempty := ⟨maxLeaves K, K, hK_conn, hK_deg, rfl⟩
  obtain ⟨G, hG_conn, hG_deg, hG_eq⟩ := Nat.sInf_mem hA_ne
  refine ⟨G, hG_conn, hG_deg, le_antisymm ?_ (linialMaxLeaf_le_maxLeaves (Fintype.card_fin n) G hG_conn hG_deg)⟩
  rw [hG_eq]
  have hbdd : BddAbove { m : ℕ | ∀ H : SimpleGraph (Fin n), H.Connected → δ ≤ H.minDegree → m ≤ maxLeaves H } :=
    ⟨maxLeaves K, fun m hm ↦ hm K hK_conn hK_deg⟩
  refine le_csSup hbdd fun H hH_conn hH_deg ↦ ?_
  exact Nat.sInf_le ⟨H, hH_conn, hH_deg, rfl⟩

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
    field_simp
    ring
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n hn G hG_conn hG_deg ↦ ?_⟩
    have hle_n : connectedDomNumber G ≤ n := by
      simpa using connectedDomNumber_le_card (G := G)
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by simpa using (by omega : 3 ≤ n)) hG_conn
    rw [Fintype.card_fin] at hmax
    have hlin : ((δ : ℝ) - 2) / ((δ : ℝ) + 1) * (n : ℝ) + c ≤ (linialMaxLeaf n δ : ℝ) := hc n hn
    have hlin_le : (linialMaxLeaf n δ : ℝ) ≤ (maxLeaves G : ℝ) :=
      Nat.cast_le.mpr (linialMaxLeaf_le_maxLeaves (Fintype.card_fin n) G hG_conn hG_deg)
    have hmax_cast : (maxLeaves G : ℝ) = (n : ℝ) - (connectedDomNumber G : ℝ) := by
      rw [hmax, Nat.cast_sub hle_n]
    rw [hfrac, sub_mul, one_mul] at hlin
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨c, fun n hn ↦ ?_⟩
    obtain ⟨G, hG_conn, hG_deg, hG_eq⟩ := exists_graph_maxLeaves_eq_linialMaxLeaf hn
    have hle_n : connectedDomNumber G ≤ n := by
      simpa using connectedDomNumber_le_card (G := G)
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by simpa using (by omega : 3 ≤ n)) hG_conn
    rw [Fintype.card_fin] at hmax
    have hcd := hc n hn G hG_conn hG_deg
    have hlin_cast : (linialMaxLeaf n δ : ℝ) = (n : ℝ) - (connectedDomNumber G : ℝ) := by
      rw [← hG_eq, hmax, Nat.cast_sub hle_n]
    rw [hfrac, sub_mul, one_mul]
    linarith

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
  intro hconj
  have _ := hb
  rw [linialConjectureFor_iff_connectedDomNumber δ hδ] at hconj
  obtain ⟨c, hc⟩ := hconj
  let α : ℝ := (b : ℝ) / (m : ℝ) - 3 / ((δ : ℝ) + 1)
  have hα : 0 < α := sub_pos.mpr hslope
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hαm : 0 < α * (m : ℝ) := mul_pos hα hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 - c) / (α * (m : ℝ)))
  obtain ⟨L, hNL, _, G, hG_conn, hG_deg, hG_cd⟩ := hfam (max N (δ + 1))
  have hN_le_L : N ≤ L := le_trans (le_max_left _ _) hNL
  have hδ_lt_L : δ + 1 ≤ L := le_trans (le_max_right _ _) hNL
  have hδ_lt_Lm : δ < L * m := by
    have hL_le : L ≤ L * m := Nat.le_mul_of_pos_right L hm
    omega
  have hcd_upper : (connectedDomNumber G : ℝ) ≤ 3 / ((δ : ℝ) + 1) * ((L * m : ℕ) : ℝ) - c :=
    hc (L * m) hδ_lt_Lm G hG_conn hG_deg
  have hcd_lower_nat : b * L ≤ connectedDomNumber G + 2 := by omega
  have hcd_lower : (b : ℝ) * (L : ℝ) - 2 ≤ (connectedDomNumber G : ℝ) := by
    have h : ((b * L : ℕ) : ℝ) ≤ ((connectedDomNumber G + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcd_lower_nat
    push_cast at h
    linarith
  have hL_gt : (2 - c) / (α * (m : ℝ)) < (L : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hN_le_L)
  have hmul : 2 - c < α * (m : ℝ) * (L : ℝ) := by
    rw [div_lt_iff₀ hαm, mul_comm (L : ℝ)] at hL_gt
    exact hL_gt
  have hid : α * (m : ℝ) * (L : ℝ) =
      (b : ℝ) * (L : ℝ) - 3 / ((δ : ℝ) + 1) * ((L * m : ℕ) : ℝ) := by
    dsimp [α]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    push_cast
    field_simp
  linarith

/-! ## Concrete baseline values (for Challenge compared theorems) -/

theorem connectedDomNumber_completeGraph (n : ℕ) (hn : 1 ≤ n) :
    connectedDomNumber (SimpleGraph.completeGraph (Fin n)) = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (one_le_connectedDomNumber SimpleGraph.connected_top)
  let v0 : Fin n := ⟨0, hn⟩
  have hC : IsConnectedDominatingSet (SimpleGraph.completeGraph (Fin n)) ({v0} : Set (Fin n)) := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [SimpleGraph.induce_singleton_eq_top]
      exact SimpleGraph.connected_top
    · by_cases hv : v = v0
      · exact Or.inl hv
      · exact Or.inr ⟨v0, Set.mem_singleton v0, Ne.symm hv⟩
  calc connectedDomNumber (SimpleGraph.completeGraph (Fin n))
    _ ≤ ({v0} : Set (Fin n)).ncard := connectedDomNumber_le_ncard hC
    _ = 1 := Set.ncard_singleton v0

theorem maxLeaves_completeGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.completeGraph (Fin n)) = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [maxLeaves_eq_sub_connectedDomNumber _ (by simpa using hn) SimpleGraph.connected_top,
    Fintype.card_fin, connectedDomNumber_completeGraph n (by omega)]

theorem connectedDomNumber_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    connectedDomNumber (SimpleGraph.cycleGraph n) = n - 2 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  subst hm
  rw [show m + 3 - 2 = m + 1 by omega]
  let G := SimpleGraph.cycleGraph (m + 3)
  refine le_antisymm ?_ ?_
  · let C : Set (Fin (m + 3)) := { v : Fin (m + 3) | v.val ≤ m }
    have hC_eq : C = Fin.castLE (by omega : m + 1 ≤ m + 3) '' Set.univ := by
      ext v
      simp only [C, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and,
        Fin.ext_iff, Fin.val_castLE]
      constructor
      · intro hv
        exact ⟨⟨v.val, by omega⟩, rfl⟩
      · rintro ⟨i, hi⟩
        rw [← hi]
        exact Nat.lt_succ_iff.mp i.isLt
    have hC_card : C.ncard = m + 1 := by
      rw [hC_eq, Set.ncard_image_of_injective Set.univ (Fin.castLE_injective _),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have h0 : (⟨0, by omega⟩ : Fin (m + 3)) ∈ C := by simp [C]
    have hreach0 : ∀ k : ℕ, (hk : k ≤ m) →
        (G.induce C).Reachable ⟨⟨0, by omega⟩, h0⟩ ⟨⟨k, by omega⟩, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hk' : k ≤ m := by omega
        have hadj : (G.induce C).Adj ⟨⟨k, by omega⟩, hk'⟩ ⟨⟨k + 1, by omega⟩, hk⟩ := by
          rw [SimpleGraph.induce_adj]
          change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩
          rw [SimpleGraph.cycleGraph_adj]
          right
          have hsucc : (⟨k + 1, by omega⟩ : Fin (m + 3)) = ⟨k, by omega⟩ + 1 := by
            ext
            simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
              Nat.mod_eq_of_lt (by omega : k + 1 < m + 3)]
          rw [hsucc, add_sub_cancel_left]
        exact (ih hk').trans hadj.reachable
    have hC_conn : (G.induce C).Connected := by
      have : Nonempty C := ⟨⟨⟨0, by omega⟩, h0⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
      exact (hreach0 u.val hu).symm.trans (hreach0 v.val hv)
    have hC_dom : ∀ v : Fin (m + 3), v ∈ C ∨ ∃ u ∈ C, G.Adj u v := by
      intro v
      by_cases hv : v.val ≤ m
      · exact Or.inl hv
      · have hcases : v.val = m + 1 ∨ v.val = m + 2 := by omega
        rcases hcases with hv1 | hv2
        · refine Or.inr ⟨⟨m, by omega⟩, by simp [C], ?_⟩
          change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj ⟨m, by omega⟩ v
          rw [SimpleGraph.cycleGraph_adj]
          right
          have hv_eq : v = ⟨m, by omega⟩ + 1 := by
            ext
            simp [hv1, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
              Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)]
          rw [hv_eq, add_sub_cancel_left]
        · refine Or.inr ⟨⟨0, by omega⟩, by simp [C], ?_⟩
          change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj ⟨0, by omega⟩ v
          rw [SimpleGraph.cycleGraph_adj]
          left
          have hv_eq : v + 1 = ⟨0, by omega⟩ := by
            ext
            simp [hv2, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
          rw [← hv_eq, add_sub_cancel_left]
    calc connectedDomNumber G
      _ ≤ C.ncard := connectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩
      _ = m + 1 := hC_card
  · obtain ⟨C, hC, hC_card⟩ :=
      exists_min_connectedDominatingSet (SimpleGraph.connected_cycleGraph_add_one (n := m + 2))
    rw [← hC_card]
    classical
    let S : Finset (Fin (m + 3)) := C.toFinset
    have hS_card : S.card = C.ncard := by
      rw [Set.toFinset_card, Set.fintypeCard_eq_ncard]
    let H := G.induce C
    have hH_conn : H.Connected := hC.1
    have hH_card_edges : S.card ≤ H.edgeFinset.card + 1 := by
      have hle := hH_conn.card_vert_le_card_edgeSet_add_one
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        Set.fintypeCard_eq_ncard, ← hS_card] at hle
    have hsum_in : ∑ u ∈ S, (G.neighborFinset u ∩ S).card = 2 * H.edgeFinset.card := by
      have hdeg_eq : ∀ u : C, H.degree u = (G.neighborFinset u.1 ∩ S).card := by
        intro u
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_map (Function.Embedding.subtype (· ∈ C)),
          SimpleGraph.map_neighborFinset_induce]
      have hsum_H := H.sum_degrees_eq_twice_card_edges
      rw [← hsum_H]
      simp_rw [hdeg_eq]
      symm
      refine Finset.sum_bij (fun u _ ↦ u.1) ?_ ?_ ?_ ?_
      · intro u _
        exact Set.mem_toFinset.mpr u.2
      · intro u₁ _ u₂ _ h
        exact Subtype.ext h
      · intro v hv
        exact ⟨⟨v, Set.mem_toFinset.mp hv⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl
    have hdeg2 : ∀ u : Fin (m + 3), (G.neighborFinset u).card ≤ 2 := by
      intro u
      have hsub : G.neighborFinset u ⊆ {u - 1, u + 1} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_neighborSet,
          show G = SimpleGraph.cycleGraph (m + 1 + 2) from rfl,
          SimpleGraph.cycleGraph_neighborSet] at hw
        simpa using hw
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsum_tot : ∑ u ∈ S, (G.neighborFinset u).card ≤ 2 * S.card := by
      calc ∑ u ∈ S, (G.neighborFinset u).card
        _ ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum fun u _ ↦ hdeg2 u
        _ = 2 * S.card := by simp [Finset.sum_const, mul_comm]
    have hsum_split : ∑ u ∈ S, (G.neighborFinset u).card =
        (∑ u ∈ S, (G.neighborFinset u \ S).card) + ∑ u ∈ S, (G.neighborFinset u ∩ S).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact (Finset.card_sdiff_add_card_inter (G.neighborFinset u) S).symm
    have hsum_out : ∑ u ∈ S, (G.neighborFinset u \ S).card ≤ 2 := by omega
    have hcompl_sub : Sᶜ ⊆ S.biUnion (fun u ↦ G.neighborFinset u \ S) := by
      intro v hv
      rw [Finset.mem_compl, Set.mem_toFinset] at hv
      obtain ⟨u, huC, hadj⟩ := (hC.2 v).resolve_left hv
      rw [Finset.mem_biUnion]
      exact ⟨u, Set.mem_toFinset.mpr huC, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset u v).mpr hadj, by simp [S, hv]⟩⟩
    have hcompl_le : Sᶜ.card ≤ 2 :=
      (Finset.card_le_card hcompl_sub).trans ((Finset.card_biUnion_le).trans hsum_out)
    have hcompl_card : Sᶜ.card = (m + 3) - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    omega

theorem maxLeaves_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    maxLeaves (SimpleGraph.cycleGraph n) = 2 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  subst hm
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := m + 2)
  rw [maxLeaves_eq_sub_connectedDomNumber _ (by simp [hn]) hconn, Fintype.card_fin,
    connectedDomNumber_cycleGraph (m + 3) hn]
  omega

theorem linialMaxLeaf_four_three : linialMaxLeaf 4 3 = 3 := by
  classical
  have : Nonempty (Fin 4) := ⟨0⟩
  let K : SimpleGraph (Fin 4) := SimpleGraph.completeGraph (Fin 4)
  have hK_deg : 3 ≤ @SimpleGraph.minDegree (Fin 4) K _ (fun _ _ ↦ Classical.propDecidable _) := by
    dsimp only [K]
    rw [minDegree_completeGraph 4 (d := fun _ _ ↦ Classical.propDecidable _)]
  have hle : linialMaxLeaf 4 3 ≤ 3 := by
    calc linialMaxLeaf 4 3
      _ ≤ maxLeaves K := linialMaxLeaf_le_maxLeaves (Fintype.card_fin 4) K SimpleGraph.connected_top hK_deg
      _ = 3 := maxLeaves_completeGraph 4 (by omega)
  have hge : 3 ≤ linialMaxLeaf 4 3 := by
    have hbdd : BddAbove { m : ℕ | ∀ G : SimpleGraph (Fin 4), G.Connected → 3 ≤ G.minDegree → m ≤ maxLeaves G } :=
      ⟨3, fun m hm ↦ (hm K SimpleGraph.connected_top hK_deg).trans_eq (maxLeaves_completeGraph 4 (by omega))⟩
    refine le_csSup hbdd fun G _ hdeg ↦ ?_
    have huniv : ∀ v : Fin 4, G.IsUniversal v := by
      intro v
      rw [← G.degree_eq_card_sub_one v, Fintype.card_fin]
      have h1 : 3 ≤ G.degree v := hdeg.trans (G.minDegree_le_degree v)
      have h2 : G.degree v < 4 := (G.degree_lt_card_verts v).trans_eq (Fintype.card_fin 4)
      omega
    have hG_top : G = K := by
      ext u v
      simp only [K, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.ne, fun hne ↦ huniv u hne⟩
    rw [hG_top, maxLeaves_completeGraph 4 (by omega)]
  exact le_antisymm hle hge

theorem w0_twelve : w0 12 = 5 := by
  unfold w0
  have h49 : Real.sqrt (4 * ((12 : ℕ) : ℝ) + 1) = 7 := by
    rw [show 4 * ((12 : ℕ) : ℝ) + 1 = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h49]
  norm_num

theorem wReg_nineteen : wReg 19 = 7 := by
  have hw0 : w0 19 = 6 := by
    unfold w0
    rw [Nat.ceil_eq_iff (by norm_num : (6 : ℕ) ≠ 0)]
    have h7 : (7 : ℝ) < Real.sqrt (4 * ((19 : ℕ) : ℝ) + 1) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h9 : Real.sqrt (4 * ((19 : ℕ) : ℝ) + 1) ≤ 9 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    norm_num at h7 h9 ⊢
    constructor <;> linarith
  unfold wReg
  rw [hw0]
  have hodd : ¬ Even (19 * (19 + 6)) := by decide
  simp [hodd]

end LinialCounterexamples
