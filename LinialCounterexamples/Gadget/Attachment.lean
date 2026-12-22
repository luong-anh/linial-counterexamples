module

public import LinialCounterexamples.Structural.Wiring

/-! # Section 5: Single-root attachment gadgets (Lemma 5)

Formalizes the single-root attachment block (`attachmentBlock`) and **Lemma 5**
(`lem:attachment`): attaching a connected rooted gadget `(W, a)` with `deg_W(a) = p` and
nonroot degrees `≥ δ` to `K_δ = P ∪ S` gives `γ_c(G_T) = (γ_c(W; a) + 3) * L - 2` and
minimum degree `δ` (with `δ`-regularity when all nonroot vertices of `W` have degree `δ`).
-/

@[expose] public section

namespace LinialCounterexamples

/-- Adjacency of the single-root attachment block on `Fin p ⊕ Fin (δ - p) ⊕ V_W`:
`P ∪ S` induces `K_δ`, `a` is adjacent to every vertex of `S`, and `V_W` carries `W`. -/
def attachmentAdj {δ p : ℕ} {V_W : Type*} (W : SimpleGraph V_W) (a : V_W) :
    Fin p ⊕ Fin (δ - p) ⊕ V_W → Fin p ⊕ Fin (δ - p) ⊕ V_W → Prop
  | .inl x₁, .inl x₂ => x₁ ≠ x₂
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inl _, .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inl y₁), .inr (.inl y₂) => y₁ ≠ y₂
  | .inr (.inl _), .inr (.inr v) => v = a
  | .inr (.inr v), .inr (.inl _) => v = a
  | .inr (.inr v₁), .inr (.inr v₂) => W.Adj v₁ v₂

  /-- The single-root attachment block as a `WiringBlock`. -/
def attachmentBlock {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ) {V_W : Type*}
    (W : SimpleGraph V_W) (hW : W.Connected) (a : V_W) :
    WiringBlock (Fin p) (Fin (δ - p)) V_W where
  graph :=
    { Adj := attachmentAdj W a
      symm := ⟨by
        rintro (x₁ | y₁ | v₁) (x₂ | y₂ | v₂) h <;>
          simp only [attachmentAdj] at h ⊢ <;>
          first | exact h.symm | exact h⟩
      loopless := ⟨by
        rintro (x | y | v) h <;> simp only [attachmentAdj] at h
        · exact h rfl
        · exact h rfl
        · exact W.irrefl h⟩ }
  nonemptyP := ⟨⟨0, hp⟩⟩
  nonemptyS := ⟨⟨0, Nat.sub_pos_of_lt hpδ⟩⟩
  nonemptyW := ⟨a⟩
  connected := by
    have : Nonempty (Fin p ⊕ Fin (δ - p) ⊕ V_W) := ⟨.inr (.inr a)⟩
    let y₀ : Fin (δ - p) := ⟨0, Nat.sub_pos_of_lt hpδ⟩
    refine ⟨fun u v => SimpleGraph.Reachable.trans (v := .inr (.inr a)) ?_
      (SimpleGraph.Reachable.symm ?_)⟩
    all_goals
      first | (clear v; revert u) | (clear u; revert v)
      rintro (x | y | w)
      · have h1 : attachmentAdj W a (.inl x) (.inr (.inl y₀)) := trivial
        have h2 : attachmentAdj W a (.inr (.inl y₀)) (.inr (.inr a)) := rfl
        refine SimpleGraph.Reachable.trans (v := Sum.inr (Sum.inl y₀)) ?_ ?_
        · exact SimpleGraph.Adj.reachable h1
        · exact SimpleGraph.Adj.reachable h2
      · have h1 : attachmentAdj W a (.inr (.inl y)) (.inr (.inr a)) := rfl
        exact SimpleGraph.Adj.reachable h1
      · refine (hW w a).map ⟨fun z => Sum.inr (Sum.inr z), ?_⟩
        intro _ _ h
        exact h
  portal_clique := fun _ _ h => h
  portal_complete_S := fun _ _ => trivial
  portal_no_W := fun _ _ h => h

theorem card_verts_ge_of_attachment {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj] (a : V_W)
    (hdeg_a : W.degree a = p) (hdeg_other : ∀ v : V_W, v ≠ a → δ ≤ W.degree v) :
    δ + 1 ≤ Fintype.card V_W := by
  have _ := hpδ
  have hne : (W.neighborFinset a).Nonempty := Finset.card_pos.mp <| by
    rw [W.card_neighborFinset_eq_degree, hdeg_a]
    omega
  obtain ⟨v, hv⟩ := hne
  have hadj : W.Adj a v := (W.mem_neighborFinset a v).mp hv
  have hv_ne : v ≠ a := (W.ne_of_adj hadj).symm
  have h1 : δ ≤ W.degree v := hdeg_other v hv_ne
  have h2 : W.degree v < Fintype.card V_W := W.degree_lt_card_verts v
  omega

private lemma attachmentBlock_S_degree {δ p : ℕ} (hpδ : p < δ) {V_W : Type*} [Fintype V_W]
    (W : SimpleGraph V_W) (a : V_W) (G : SimpleGraph (Fin p ⊕ Fin (δ - p) ⊕ V_W))
    [DecidableRel G.Adj] (hAdj : ∀ u v, G.Adj u v ↔ attachmentAdj W a u v)
    (y : Fin (δ - p)) :
    G.degree (.inr (.inl y)) = δ := by
  let S₀ : Finset (Fin (δ - p)) := Finset.univ.erase y
  let e : G.neighborFinset (.inr (.inl y)) ≃ Fin p ⊕ S₀ ⊕ Unit :=
    { toFun := fun ⟨z, hz⟩ =>
        match z, hz with
        | .inl x, _ => .inl x
        | .inr (.inl y'), hz =>
          .inr (.inl ⟨y', Finset.mem_erase.mpr
            ⟨((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hz)).symm, Finset.mem_univ _⟩⟩)
        | .inr (.inr _), _ => .inr (.inr ())
      invFun := fun
        | .inl x => ⟨.inl x, (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr trivial)⟩
        | .inr (.inl ⟨y', hy'⟩) =>
          ⟨.inr (.inl y'),
            (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr (Finset.mem_erase.mp hy').1.symm)⟩
        | .inr (.inr ()) =>
          ⟨.inr (.inr a), (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr rfl)⟩
      left_inv := by
        rintro ⟨x | y' | w, hw⟩
        · rfl
        · rfl
        · have hwa : w = a := (hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hw)
          subst hwa
          rfl
      right_inv := by
        rintro (x | ⟨y', hy'⟩ | ⟨⟩) <;> rfl }
  have hcard : G.degree (.inr (.inl y)) = Fintype.card (Fin p ⊕ S₀ ⊕ Unit) := by
    rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe (G.neighborFinset (.inr (.inl y)))]
    exact Fintype.card_congr e
  rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin,
    Fintype.card_unit, Nat.sub_add_cancel (Nat.sub_pos_of_lt hpδ), add_comm,
    Nat.sub_add_cancel hpδ.le]

private lemma attachmentBlock_a_degree {δ p : ℕ} {V_W : Type*} [Fintype V_W]
    (W : SimpleGraph V_W) [DecidableRel W.Adj] (a : V_W)
    (G : SimpleGraph (Fin p ⊕ Fin (δ - p) ⊕ V_W)) [DecidableRel G.Adj]
    (hAdj : ∀ u v, G.Adj u v ↔ attachmentAdj W a u v) :
    G.degree (.inr (.inr a)) = (δ - p) + W.degree a := by
  let e : G.neighborFinset (.inr (.inr a)) ≃ Fin (δ - p) ⊕ W.neighborFinset a :=
    { toFun := fun ⟨z, hz⟩ =>
        match z, hz with
        | .inl x, hz =>
          False.elim ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hz))
        | .inr (.inl y), _ => .inl y
        | .inr (.inr w), hz =>
          .inr ⟨w, (W.mem_neighborFinset _ _).mpr ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hz))⟩
      invFun := fun
        | .inl y => ⟨.inr (.inl y), (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr rfl)⟩
        | .inr ⟨w, hw⟩ =>
          ⟨.inr (.inr w),
            (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr ((W.mem_neighborFinset _ _).mp hw))⟩
      left_inv := by
        rintro ⟨x | y | w, hw⟩
        · exact False.elim ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hw))
        · rfl
        · rfl
      right_inv := by
        rintro (y | ⟨w, hw⟩) <;> rfl }
  rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe (G.neighborFinset (.inr (.inr a))),
    Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
    W.card_neighborFinset_eq_degree]

private lemma attachmentBlock_nonroot_degree {δ p : ℕ} {V_W : Type*} [Fintype V_W]
    (W : SimpleGraph V_W) [DecidableRel W.Adj] (a : V_W)
    (G : SimpleGraph (Fin p ⊕ Fin (δ - p) ⊕ V_W)) [DecidableRel G.Adj]
    (hAdj : ∀ u v, G.Adj u v ↔ attachmentAdj W a u v) {v : V_W} (hv : v ≠ a) :
    G.degree (.inr (.inr v)) = W.degree v := by
  let e : G.neighborFinset (.inr (.inr v)) ≃ W.neighborFinset v :=
    { toFun := fun ⟨z, hz⟩ =>
        match z, hz with
        | .inl x, hz =>
          False.elim ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hz))
        | .inr (.inl y), hz =>
          False.elim (hv ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hz)))
        | .inr (.inr w), hz =>
          ⟨w, (W.mem_neighborFinset _ _).mpr ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hz))⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨.inr (.inr w),
          (G.mem_neighborFinset _ _).mpr ((hAdj _ _).mpr ((W.mem_neighborFinset _ _).mp hw))⟩
      left_inv := by
        rintro ⟨x | y | w, hw⟩
        · exact False.elim ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hw))
        · exact False.elim (hv ((hAdj _ _).mp ((G.mem_neighborFinset _ _).mp hw)))
        · rfl
      right_inv := fun ⟨w, hw⟩ => rfl }
  rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe (G.neighborFinset (.inr (.inr v))),
    Fintype.card_congr e, Fintype.card_coe, W.card_neighborFinset_eq_degree]

private lemma iso_degree_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (v : V₁) :
    G₁.degree v = G₂.degree (e v) := by
  let f : G₁.neighborFinset v ≃ G₂.neighborFinset (e v) :=
    { toFun := fun ⟨u, hu⟩ =>
        ⟨e u, (G₂.mem_neighborFinset _ _).mpr (e.map_adj_iff.mpr ((G₁.mem_neighborFinset _ _).mp hu))⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨e.symm w, (G₁.mem_neighborFinset _ _).mpr (e.map_adj_iff.mp (by
          simpa using (G₂.mem_neighborFinset _ _).mp hw))⟩
      left_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }
  rw [← G₁.card_neighborFinset_eq_degree, ← Fintype.card_coe (G₁.neighborFinset v),
    Fintype.card_congr f, Fintype.card_coe, G₂.card_neighborFinset_eq_degree]

private lemma attachment_reduced_rootedConnectedDomNumber {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj]
    (hW : W.Connected) (a : V_W)
    (hdeg_a : W.degree a = p) (hdeg_other : ∀ v : V_W, v ≠ a → δ ≤ W.degree v) :
    rootedConnectedDomNumber
        ((attachmentBlock hp hpδ W hW a).reducedGraph ⟨0, hp⟩)
        (WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) V_W ⟨0, hp⟩) =
      rootedConnectedDomNumber W a + 2 := by
  let q : Fin p := ⟨0, hp⟩
  let B := attachmentBlock hp hpδ W hW a
  let B' := B.reducedGraph q
  let q' := WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) V_W q
  let mkS : Fin (δ - p) → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) V_W q :=
    fun y => ⟨.inr (.inl y), trivial⟩
  let mkW : V_W → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) V_W q :=
    fun v => ⟨.inr (.inr v), trivial⟩
  have hmkW_inj : Function.Injective mkW := by
    intro v₁ v₂ h
    cases h
    rfl
  refine le_antisymm ?_ ?_
  · obtain ⟨C_W, hC_W, ha_W, hcard_W⟩ := exists_min_rooted_cds hW a
    let y₀ : Fin (δ - p) := ⟨0, Nat.sub_pos_of_lt hpδ⟩
    let D : Set (WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) V_W q) :=
      insert q' (insert (mkS y₀) (mkW '' C_W))
    have hq'_mem : q' ∈ D := Set.mem_insert _ _
    have hmka_mem : mkW a ∈ D :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha_W))
    have hmky_mem : mkS y₀ ∈ D :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hD_conn : (B'.induce D).Connected := by
      have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
      let mka : D := ⟨mkW a, hmka_mem⟩
      let fW : W.induce C_W →g B'.induce D :=
        ⟨fun v => ⟨mkW v.1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_image_of_mem _ v.2))⟩,
          fun {u v} h => h⟩
      have hreach : ∀ d : D, (B'.induce D).Reachable d mka := by
        rintro ⟨z, hz⟩
        rcases hz with rfl | rfl | ⟨v, hv, rfl⟩
        · have h1 : (B'.induce D).Adj ⟨q', hq'_mem⟩ ⟨mkS y₀, hmky_mem⟩ := trivial
          have h2 : (B'.induce D).Adj ⟨mkS y₀, hmky_mem⟩ mka := rfl
          exact h1.reachable.trans h2.reachable
        · exact (show (B'.induce D).Adj ⟨mkS y₀, hmky_mem⟩ mka from rfl).reachable
        · exact (hC_W.1 ⟨v, hv⟩ ⟨a, ha_W⟩).map fW
      exact ⟨fun d₁ d₂ => (hreach d₁).trans (hreach d₂).symm⟩
    have hD_dom : ∀ z, z ∈ D ∨ ∃ u ∈ D, B'.Adj u z := by
      rintro ⟨x | y | v, hz⟩
      · have hxq : x = q := hz
        subst hxq
        exact Or.inl hq'_mem
      · exact Or.inr ⟨q', hq'_mem, trivial⟩
      · rcases hC_W.2 v with hv | ⟨w, hw, hadj⟩
        · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hv)))
        · exact Or.inr ⟨mkW w,
            Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hw)),
            hadj⟩
    have hmkS_not : mkS y₀ ∉ mkW '' C_W := by
      rintro ⟨v, _, hv⟩
      have h' := congrArg Subtype.val hv
      dsimp [mkS, mkW] at h'
      cases h'
    have hq'_not : q' ∉ insert (mkS y₀) (mkW '' C_W) := by
      rintro (h | ⟨v, _, hv⟩)
      · have h' := congrArg Subtype.val h
        dsimp [q', mkS] at h'
        cases h'
      · have h' := congrArg Subtype.val hv
        dsimp [q', mkW] at h'
        cases h'
    have hD_card : D.ncard = rootedConnectedDomNumber W a + 2 := by
      rw [← hcard_W]
      dsimp only [D]
      rw [Set.ncard_insert_of_notMem hq'_not, Set.ncard_insert_of_notMem hmkS_not,
        Set.ncard_image_of_injective C_W hmkW_inj]
    calc rootedConnectedDomNumber B' q'
      _ ≤ D.ncard := rootedConnectedDomNumber_le_ncard ⟨hD_conn, hD_dom⟩ hq'_mem
      _ = rootedConnectedDomNumber W a + 2 := hD_card
  · obtain ⟨D, hD, hq'_mem, hcard_D⟩ := exists_min_rooted_cds (reducedGraph_connected B q) q'
    let C_W : Set V_W := { v : V_W | mkW v ∈ D }
    have hw_card : δ + 1 ≤ Fintype.card V_W :=
      card_verts_ge_of_attachment hp hpδ W a hdeg_a hdeg_other
    let _ := Classical.decEq V_W
    have hball_lt : (insert a (W.neighborFinset a)).card < (Finset.univ : Finset V_W).card := by
      have h1 : (insert a (W.neighborFinset a)).card ≤ (W.neighborFinset a).card + 1 :=
        Finset.card_insert_le _ _
      rw [W.card_neighborFinset_eq_degree, hdeg_a] at h1
      rw [Finset.card_univ]
      omega
    obtain ⟨v₀, _, hv₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hball_lt
    simp only [Finset.mem_insert, W.mem_neighborFinset, not_or] at hv₀_not
    obtain ⟨hv₀_ne, hv₀_not_adj⟩ := hv₀_not
    have hex_nonroot : ∃ v₁ : V_W, v₁ ≠ a ∧ mkW v₁ ∈ D := by
      rcases hD.2 (mkW v₀) with hv₀D | ⟨⟨x | y | w, hu⟩, huD, hadj⟩
      · exact ⟨v₀, hv₀_ne, hv₀D⟩
      · exact False.elim hadj
      · exact False.elim (hv₀_ne hadj)
      · refine ⟨w, fun hwa => hv₀_not_adj (hwa ▸ hadj), huD⟩
    obtain ⟨v₁, hv₁_ne, hv₁_mem⟩ := hex_nonroot
    obtain ⟨walk_qv₁⟩ := hD.1 ⟨q', hq'_mem⟩ ⟨mkW v₁, hv₁_mem⟩
    have walk_hits_S : ∀ {x y : D}, (B'.induce D).Walk x y → x.1 = q' → y.1 ≠ q' →
        ∃ s : Fin (δ - p), mkS s ∈ D := by
      intro x y p' hx hy
      cases p' with
      | nil => exact False.elim (hy hx)
      | @cons _ z _ hadj _ =>
        have hadj' : B'.Adj x.1 z.1 := hadj
        rcases z with ⟨⟨x' | y' | v', hz'⟩, hzD⟩
        · have : x' = q := hz'
          subst this
          rw [hx] at hadj'
          exact False.elim (B'.irrefl hadj')
        · exact ⟨y', hzD⟩
        · rw [hx] at hadj'
          exact False.elim hadj'
    obtain ⟨s₀, hs₀_mem⟩ := walk_hits_S walk_qv₁ rfl (by
      intro h
      have h' := congrArg Subtype.val h
      dsimp [mkW, q'] at h'
      cases h')
    have walk_hits_a : ∀ {x y : D}, (B'.induce D).Walk x y →
        (¬ ∃ v : V_W, x.1 = mkW v) → (∃ v : V_W, y.1 = mkW v) → mkW a ∈ D := by
      intro x y p'
      induction p' with
      | nil =>
        intro hx hy
        exact False.elim (hx hy)
      | @cons u z w hadj q_walk ih =>
        intro hu hw
        by_cases hzW : ∃ v : V_W, z.1 = mkW v
        · obtain ⟨v, hvz⟩ := hzW
          have hva : v = a := by
            have hadj' : B'.Adj u.1 z.1 := hadj
            rcases u with ⟨⟨x' | y' | u', _⟩, huD⟩
            · rw [hvz] at hadj'
              exact False.elim hadj'
            · rw [hvz] at hadj'
              exact hadj'
            · exact False.elim (hu ⟨u', rfl⟩)
          subst hva
          rw [← hvz]
          exact z.2
        · exact ih hzW hw
    have ha_CW : a ∈ C_W := walk_hits_a walk_qv₁ (by rintro ⟨v, h⟩; cases h) ⟨v₁, rfl⟩
    have hCW_dom : ∀ v : V_W, v ∈ C_W ∨ ∃ u ∈ C_W, W.Adj u v := by
      intro v
      rcases hD.2 (mkW v) with hvD | ⟨⟨x | y | w, _⟩, huD, hadj⟩
      · exact Or.inl hvD
      · exact False.elim hadj
      · have hva : v = a := hadj
        subst hva
        exact Or.inl ha_CW
      · exact Or.inr ⟨w, huD, hadj⟩
    have hCW_conn : (W.induce C_W).Connected := by
      have : Nonempty C_W := ⟨⟨a, ha_CW⟩⟩
      have walk_in_CW : ∀ {x y : D}, (B'.induce D).Walk x y →
          ∀ (v : V_W) (hv : v ∈ C_W), x.1 = mkW v →
          (W.induce C_W).Reachable ⟨v, hv⟩ ⟨a, ha_CW⟩ ∨
            ∃ (w : V_W) (hw : w ∈ C_W), y.1 = mkW w ∧
              (W.induce C_W).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
        intro x y p'
        induction p' with
        | nil =>
          intro v hv hx
          exact Or.inr ⟨v, hv, hx, SimpleGraph.Reachable.refl _⟩
        | @cons u z _ hadj q_walk ih =>
          intro v hv hu
          have hadj' : B'.Adj u.1 z.1 := hadj
          rcases z with ⟨⟨x' | y' | v', hz'⟩, hzD⟩
          · rw [hu] at hadj'
            exact False.elim hadj'
          · rw [hu] at hadj'
            have hva : v = a := hadj'
            subst hva
            exact Or.inl (SimpleGraph.Reachable.refl _)
          · have hadjW : W.Adj v v' := by
              rw [hu] at hadj'
              exact hadj'
            have hadj_ind : (W.induce C_W).Adj ⟨v, hv⟩ ⟨v', hzD⟩ := hadjW
            rcases ih v' hzD rfl with h_a | ⟨w, hw, hy, h_w⟩
            · exact Or.inl (hadj_ind.reachable.trans h_a)
            · exact Or.inr ⟨w, hw, hy, hadj_ind.reachable.trans h_w⟩
      have hreach_a : ∀ v : C_W, (W.induce C_W).Reachable v ⟨a, ha_CW⟩ := by
        rintro ⟨v, hv⟩
        obtain ⟨p'⟩ := hD.1 ⟨mkW v, hv⟩ ⟨mkW a, ha_CW⟩
        rcases walk_in_CW p' v hv rfl with h_a | ⟨w, hw, hy, h_w⟩
        · exact h_a
        · have hwa : a = w := hmkW_inj hy
          subst hwa
          exact h_w
      exact ⟨fun u v => (hreach_a u).trans (hreach_a v).symm⟩
    have hCW_le : rootedConnectedDomNumber W a ≤ C_W.ncard :=
      rootedConnectedDomNumber_le_ncard ⟨hCW_conn, hCW_dom⟩ ha_CW
    have hsub : insert q' (insert (mkS s₀) (mkW '' C_W)) ⊆ D := by
      rintro z (rfl | rfl | ⟨v, hv, rfl⟩)
      · exact hq'_mem
      · exact hs₀_mem
      · exact hv
    have hmkS_not : mkS s₀ ∉ mkW '' C_W := by
      rintro ⟨v, _, hv⟩
      have h' := congrArg Subtype.val hv
      dsimp [mkS, mkW] at h'
      cases h'
    have hq'_not : q' ∉ insert (mkS s₀) (mkW '' C_W) := by
      rintro (h | ⟨v, _, hv⟩)
      · have h' := congrArg Subtype.val h
        dsimp [q', mkS] at h'
        cases h'
      · have h' := congrArg Subtype.val hv
        dsimp [q', mkW] at h'
        cases h'
    have hcard_sub : (insert q' (insert (mkS s₀) (mkW '' C_W))).ncard = C_W.ncard + 2 := by
      rw [Set.ncard_insert_of_notMem hq'_not, Set.ncard_insert_of_notMem hmkS_not,
        Set.ncard_image_of_injective C_W hmkW_inj]
    have hle_D : C_W.ncard + 2 ≤ D.ncard := by
      rw [← hcard_sub]
      exact Set.ncard_le_ncard hsub (Set.toFinite D)
    change rootedConnectedDomNumber W a + 2 ≤ rootedConnectedDomNumber (B.reducedGraph q) q'
    omega

open Classical in
/-- **Lemma 5** (`lem:attachment`, Single-root attachment). Proven for all `1 ≤ p < δ` (and hence
for `δ ≥ 4`, `p ∈ {2, 3}` with `p < δ`): wiring `L ≥ 2` copies of the attachment block along a
connected `p`-regular loopless multigraph `T` yields a connected simple graph on
`n = L * (δ + w)` vertices of minimum degree `δ` with `γ_c(G_T) = (γ_c(W; a) + 3) * L - 2`,
and `δ`-regular whenever every nonroot vertex of `W` has degree `δ`. -/
theorem lemma5_attachment {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj]
    (hW : W.Connected) (a : V_W)
    (hdeg_a : W.degree a = p) (hdeg_other : ∀ v : V_W, v ≠ a → δ ≤ W.degree v)
    {L : ℕ} (hL : 2 ≤ L) (T : SimpleGraph.LooplessMultigraph (Fin L))
    (hT : T.Connected) (hreg : T.IsRegularOfDegree p) :
    ∃ G : SimpleGraph (Fin (L * (δ + Fintype.card V_W))),
      G.Connected ∧
      G.minDegree = δ ∧
      connectedDomNumber G = (rootedConnectedDomNumber W a + 3) * L - 2 ∧
      ((∀ v : V_W, v ≠ a → W.degree v = δ) → G.IsRegularOfDegree δ) := by
  let B := attachmentBlock hp hpδ W hW a
  have hreg' : T.IsRegularOfDegree (Fintype.card (Fin p)) := by simpa using hreg
  obtain ⟨assign⟩ := exists_portalAssign hreg'
  have hm : Fintype.card (Fin p) + Fintype.card (Fin (δ - p)) + Fintype.card V_W =
      δ + Fintype.card V_W := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  let GW := wiredGraph B T assign
  have hGW_deg_portal : ∀ (i : Fin L) (x : Fin p), GW.degree (i, .inl x) = δ := by
    intro i x
    rw [wiredGraph_portal_degree B hreg' assign i x, Fintype.card_fin, Fintype.card_fin]
    omega
  have hGW_deg_S : ∀ (i : Fin L) (y : Fin (δ - p)), GW.degree (i, .inr (.inl y)) = δ := by
    intro i y
    rw [wiredGraph_nonportal_degree B assign i (.inl y)]
    exact attachmentBlock_S_degree hpδ W a B.graph (fun _ _ => Iff.rfl) y
  have hGW_deg_a : ∀ (i : Fin L), GW.degree (i, .inr (.inr a)) = δ := by
    intro i
    rw [wiredGraph_nonportal_degree B assign i (.inr a),
      attachmentBlock_a_degree W a B.graph (fun _ _ => Iff.rfl), hdeg_a]
    omega
  have hGW_deg_other : ∀ (i : Fin L) {v : V_W}, v ≠ a → GW.degree (i, .inr (.inr v)) = W.degree v := by
    intro i v hv
    rw [wiredGraph_nonportal_degree B assign i (.inr v)]
    exact attachmentBlock_nonroot_degree W a B.graph (fun _ _ => Iff.rfl) hv
  have hGW_min : GW.minDegree = δ := by
    have : Nonempty (Fin L × (Fin p ⊕ Fin (δ - p) ⊕ V_W)) :=
      ⟨(⟨0, by omega⟩, .inl ⟨0, hp⟩)⟩
    refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree GW δ ?_)
    · exact (GW.minDegree_le_degree (⟨0, by omega⟩, .inl ⟨0, hp⟩)).trans_eq
        (hGW_deg_portal ⟨0, by omega⟩ ⟨0, hp⟩)
    · rintro ⟨i, x | y | v⟩
      · exact (hGW_deg_portal i x).ge
      · exact (hGW_deg_S i y).ge
      · by_cases hva : v = a
        · subst hva
          exact (hGW_deg_a i).ge
        · rw [hGW_deg_other i hva]
          exact hdeg_other v hva
  have hG_conn : G.Connected := e.connected_iff.mpr (wiredGraph_connected B hT assign)
  have hG_min : G.minDegree = δ := by
    have heq := e.minDegree_eq
    convert heq.trans hGW_min
  have hG_cd : connectedDomNumber G = (rootedConnectedDomNumber W a + 3) * L - 2 := by
    rw [connectedDomNumber_eq_of_iso e,
      lemma2_wiring (by simpa using hL) B hT hreg' assign ⟨0, hp⟩,
      attachment_reduced_rootedConnectedDomNumber hp hpδ W hW a hdeg_a hdeg_other,
      Fintype.card_fin, add_assoc]
  have hG_reg : (∀ v : V_W, v ≠ a → W.degree v = δ) → G.IsRegularOfDegree δ := by
    intro hregW u
    rw [iso_degree_eq e u]
    generalize e u = z
    rcases z with ⟨i, x | y | v⟩
    · exact hGW_deg_portal i x
    · exact hGW_deg_S i y
    · by_cases hva : v = a
      · subst hva
        exact hGW_deg_a i
      · rw [hGW_deg_other i hva]
        exact hregW v hva
  exact ⟨G, hG_conn, hG_min, hG_cd, hG_reg⟩

end LinialCounterexamples
