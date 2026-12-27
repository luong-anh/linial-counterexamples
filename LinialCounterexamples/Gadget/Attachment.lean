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

def attachmentGraph {δ p : ℕ} {V_W : Type*} (W : SimpleGraph V_W) (a : V_W) :
    SimpleGraph (Fin p ⊕ Fin (δ - p) ⊕ V_W) where
  Adj := attachmentAdj W a
  symm := ⟨by
    rintro (x₁ | y₁ | v₁) (x₂ | y₂ | v₂) h <;> simp only [attachmentAdj] at h ⊢ <;>
      first | exact h.symm | exact h⟩
  loopless := ⟨by
    rintro (x | y | v) h <;> simp only [attachmentAdj] at h
    · exact h rfl
    · exact h rfl
    · exact W.irrefl h⟩

  /-- The single-root attachment block as a `WiringBlock`. -/
def attachmentBlock {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ) {V_W : Type*}
    (W : SimpleGraph V_W) (hW : W.Connected) (a : V_W) :
    WiringBlock (Fin p) (Fin (δ - p)) V_W where
  graph := attachmentGraph W a
  nonemptyP := ⟨⟨0, hp⟩⟩
  nonemptyS := ⟨⟨0, Nat.sub_pos_of_lt hpδ⟩⟩
  nonemptyW := ⟨a⟩
  connected := by
    let G : SimpleGraph (Fin p ⊕ Fin (δ - p) ⊕ V_W) := attachmentGraph W a
    have : Nonempty (Fin p ⊕ Fin (δ - p) ⊕ V_W) := ⟨.inr (.inr a)⟩
    let y₀ : Fin (δ - p) := ⟨0, Nat.sub_pos_of_lt hpδ⟩
    have hreach : ∀ u : Fin p ⊕ Fin (δ - p) ⊕ V_W, G.Reachable u (.inr (.inr a)) := by
      rintro (x | y | w)
      · exact (show G.Adj (.inl x) (.inr (.inl y₀)) from trivial).reachable.trans
          (show G.Adj (.inr (.inl y₀)) (.inr (.inr a)) from rfl).reachable
      · exact (show G.Adj (.inr (.inl y)) (.inr (.inr a)) from rfl).reachable
      · exact (hW w a).map (⟨fun z => Sum.inr (Sum.inr z), id⟩ : W →g G)
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  portal_clique := fun _ _ h => h
  portal_complete_S := fun _ _ => trivial
  portal_no_W := fun _ _ h => h

theorem card_verts_ge_of_attachment {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj] (a : V_W)
    (hdeg_a : W.degree a = p) (hdeg_other : ∀ v : V_W, v ≠ a → δ ≤ W.degree v) :
    δ + 1 ≤ Fintype.card V_W := by
  have _ := hpδ
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [W.card_neighborFinset_eq_degree, hdeg_a]; omega)
  have h1 := hdeg_other v (W.ne_of_adj ((W.mem_neighborFinset a v).mp hv)).symm
  have h2 := W.degree_lt_card_verts v; omega

open Classical in
private lemma attachmentBlock_S_degree {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) (hW : W.Connected) (a : V_W)
    (y : Fin (δ - p)) :
    (attachmentBlock hp hpδ W hW a).graph.degree (.inr (.inl y)) = δ := by
  let G := (attachmentBlock hp hpδ W hW a).graph
  let N_P : Finset (Fin p ⊕ Fin (δ - p) ⊕ V_W) := Finset.univ.image Sum.inl
  let N_S : Finset (Fin p ⊕ Fin (δ - p) ⊕ V_W) := (Finset.univ.erase y).image (Sum.inr ∘ Sum.inl)
  have hnf : G.neighborFinset (.inr (.inl y)) = insert (.inr (.inr a)) (N_P ∪ N_S) := by
    ext (x | y' | v) <;>
      (rw [SimpleGraph.mem_neighborFinset]
       simp [G, attachmentBlock, attachmentGraph, attachmentAdj, N_P, N_S, ne_comm])
  have hnot : (Sum.inr (.inr a) : Fin p ⊕ Fin (δ - p) ⊕ V_W) ∉ N_P ∪ N_S := by simp [N_P, N_S]
  have hdisj : Disjoint N_P N_S := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [N_P, N_S, Finset.mem_image, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at h1 h2
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
  rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnot,
    Finset.card_union_of_disjoint hdisj]
  simp only [N_P, N_S, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
    Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]; omega

open Classical in
private lemma attachmentBlock_a_degree {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj]
    (hW : W.Connected) (a : V_W) :
    (attachmentBlock hp hpδ W hW a).graph.degree (.inr (.inr a)) = (δ - p) + W.degree a := by
  let G := (attachmentBlock hp hpδ W hW a).graph
  let N_S : Finset (Fin p ⊕ Fin (δ - p) ⊕ V_W) := Finset.univ.image (Sum.inr ∘ Sum.inl)
  let N_W : Finset (Fin p ⊕ Fin (δ - p) ⊕ V_W) := (W.neighborFinset a).image (Sum.inr ∘ Sum.inr)
  have hnf : G.neighborFinset (.inr (.inr a)) = N_S ∪ N_W := by
    ext (x | y | w) <;> (rw [SimpleGraph.mem_neighborFinset]; simp [G, attachmentBlock, attachmentGraph, attachmentAdj, N_S, N_W])
  have hdisj : Disjoint N_S N_W := Finset.disjoint_left.mpr fun z h1 h2 => by
    simp only [N_S, N_W, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
  rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint hdisj]
  simp only [N_S, N_W, Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective),
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective),
    Finset.card_univ, Fintype.card_fin, W.card_neighborFinset_eq_degree]

open Classical in
private lemma attachmentBlock_nonroot_degree {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj]
    (hW : W.Connected) (a : V_W) {v : V_W} (hv : v ≠ a) :
    (attachmentBlock hp hpδ W hW a).graph.degree (.inr (.inr v)) = W.degree v := by
  let G := (attachmentBlock hp hpδ W hW a).graph
  have hnf : G.neighborFinset (.inr (.inr v)) =
      (W.neighborFinset v).image (Sum.inr ∘ Sum.inr) := by
    ext (x | y | w) <;> (rw [SimpleGraph.mem_neighborFinset]; simp [G, attachmentBlock, attachmentGraph, attachmentAdj, hv])
  rw [← G.card_neighborFinset_eq_degree, hnf,
    Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective),
    W.card_neighborFinset_eq_degree]

private lemma attachment_insert_ncard {δ p : ℕ} (hp : 1 ≤ p) {V_W : Type*} [Finite V_W]
    (y : Fin (δ - p)) (C_W : Set V_W) :
    let q : Fin p := ⟨0, hp⟩
    let q' := WiringBlock.reducedRoot (Fin p) (Fin (δ - p)) V_W q
    let mkS : Fin (δ - p) → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) V_W q :=
      fun s => ⟨.inr (.inl s), trivial⟩
    let mkW : V_W → WiringBlock.reducedVerts (Fin p) (Fin (δ - p)) V_W q :=
      fun v => ⟨.inr (.inr v), trivial⟩
    (insert q' (insert (mkS y) (mkW '' C_W))).ncard = C_W.ncard + 2 := by
  intro q q' mkS mkW
  have hmkS_not : mkS y ∉ mkW '' C_W := by rintro ⟨_, _, hv⟩; cases congrArg Subtype.val hv
  have hq'_not : q' ∉ insert (mkS y) (mkW '' C_W) := by
    rintro (h | ⟨_, _, hv⟩) <;> cases congrArg Subtype.val (by first | exact h | exact hv)
  rw [Set.ncard_insert_of_notMem hq'_not, Set.ncard_insert_of_notMem hmkS_not,
    Set.ncard_image_of_injective C_W (fun _ _ h => Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h)))]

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
  have hmkW_inj : Function.Injective mkW := fun _ _ h =>
    Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
  refine le_antisymm ?_ ?_
  · obtain ⟨C_W, hC_W, ha_W, hcard_W⟩ := exists_min_rooted_cds hW a
    let y₀ : Fin (δ - p) := ⟨0, Nat.sub_pos_of_lt hpδ⟩
    let D : Set _ := insert q' (insert (mkS y₀) (mkW '' C_W))
    have hq'_mem : q' ∈ D := Set.mem_insert _ _
    have hmky_mem : mkS y₀ ∈ D := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hmka_mem : mkW a ∈ D :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha_W))
    have hD_conn : (B'.induce D).Connected := by
      have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
      let fW : W.induce C_W →g B'.induce D :=
        ⟨fun v => ⟨mkW v.1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_image_of_mem _ v.2))⟩, id⟩
      have hreach : ∀ d : D, (B'.induce D).Reachable d ⟨mkW a, hmka_mem⟩ := by
        rintro ⟨_, rfl | rfl | ⟨v, hv, rfl⟩⟩
        · exact (show (B'.induce D).Adj ⟨q', hq'_mem⟩ ⟨mkS y₀, hmky_mem⟩ from trivial).reachable.trans
            (show (B'.induce D).Adj ⟨mkS y₀, hmky_mem⟩ ⟨mkW a, hmka_mem⟩ from rfl).reachable
        · exact (show (B'.induce D).Adj ⟨mkS y₀, hmky_mem⟩ ⟨mkW a, hmka_mem⟩ from rfl).reachable
        · exact (hC_W.1 ⟨v, hv⟩ ⟨a, ha_W⟩).map fW
      exact ⟨fun d₁ d₂ => (hreach d₁).trans (hreach d₂).symm⟩
    have hD_dom : ∀ z, z ∈ D ∨ ∃ u ∈ D, B'.Adj u z := by
      rintro ⟨x | _ | v, hz⟩
      · exact Or.inl (by have hxq : x = q := hz; subst hxq; exact hq'_mem)
      · exact Or.inr ⟨q', hq'_mem, trivial⟩
      · exact (hC_W.2 v).elim
          (fun hv => Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hv))))
          (fun ⟨w, hw, hadj⟩ => Or.inr ⟨mkW w,
            Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hw)), hadj⟩)
    exact (rootedConnectedDomNumber_le_ncard ⟨hD_conn, hD_dom⟩ hq'_mem).trans_eq
      ((attachment_insert_ncard hp y₀ C_W).trans (by rw [hcard_W]))
  · obtain ⟨D, hD, hq'_mem, hcard_D⟩ := exists_min_rooted_cds (reducedGraph_connected B q) q'
    let C_W : Set V_W := { v : V_W | mkW v ∈ D }
    have hw_card := card_verts_ge_of_attachment hp hpδ W a hdeg_a hdeg_other
    let _ := Classical.decEq V_W
    have hball_lt : (insert a (W.neighborFinset a)).card < (Finset.univ : Finset V_W).card := by
      have := Finset.card_insert_le a (W.neighborFinset a)
      rw [W.card_neighborFinset_eq_degree, hdeg_a] at this; rw [Finset.card_univ]; omega
    obtain ⟨v₀, _, hv₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hball_lt
    simp only [Finset.mem_insert, W.mem_neighborFinset, not_or] at hv₀_not
    obtain ⟨v₁, _, hv₁_mem⟩ : ∃ v₁ : V_W, v₁ ≠ a ∧ mkW v₁ ∈ D := by
      rcases hD.2 (mkW v₀) with hv₀D | ⟨⟨_ | _ | w, _⟩, huD, hadj⟩
      · exact ⟨v₀, hv₀_not.1, hv₀D⟩
      · exact hadj.elim
      · exact (hv₀_not.1 hadj).elim
      · exact ⟨w, fun hwa => hv₀_not.2 (hwa ▸ hadj), huD⟩
    obtain ⟨walk_qv₁⟩ := hD.1 ⟨q', hq'_mem⟩ ⟨mkW v₁, hv₁_mem⟩
    have walk_hits_S : ∀ {x y : D}, (B'.induce D).Walk x y → x.1 = q' → y.1 ≠ q' →
        ∃ s : Fin (δ - p), mkS s ∈ D := by
      intro x y p' hx hy; cases p' with
      | nil => exact (hy hx).elim
      | @cons _ z _ hadj _ =>
        have hadj' : B'.Adj x.1 z.1 := hadj
        rcases z with ⟨⟨x' | y' | _, hz'⟩, hzD⟩
        · have : x' = q := hz'; subst this; rw [hx] at hadj'; exact (B'.irrefl hadj').elim
        · exact ⟨y', hzD⟩
        · rw [hx] at hadj'; exact hadj'.elim
    obtain ⟨s₀, hs₀_mem⟩ := walk_hits_S walk_qv₁ rfl (fun h => by cases congrArg Subtype.val h)
    have walk_hits_a : ∀ {x y : D}, (B'.induce D).Walk x y →
        (¬ ∃ v : V_W, x.1 = mkW v) → (∃ v : V_W, y.1 = mkW v) → mkW a ∈ D := by
      intro x y p'; induction p' with
      | nil => intro hx hy; exact (hx hy).elim
      | @cons u z _ hadj _ ih =>
        intro hu hw
        by_cases hzW : ∃ v : V_W, z.1 = mkW v
        · obtain ⟨v, hvz⟩ := hzW
          have hva : v = a := by
            have hadj' : B'.Adj u.1 z.1 := hadj
            rcases u with ⟨⟨_ | _ | u', _⟩, _⟩
            · rw [hvz] at hadj'; exact hadj'.elim
            · rw [hvz] at hadj'; exact hadj'
            · exact (hu ⟨u', rfl⟩).elim
          rw [← hva, ← hvz]; exact z.2
        · exact ih hzW hw
    have ha_CW : a ∈ C_W := walk_hits_a walk_qv₁ (by rintro ⟨_, h⟩; cases h) ⟨v₁, rfl⟩
    have hCW_dom : ∀ v : V_W, v ∈ C_W ∨ ∃ u ∈ C_W, W.Adj u v := fun v => by
      rcases hD.2 (mkW v) with hvD | ⟨⟨_ | _ | w, _⟩, huD, hadj⟩
      · exact Or.inl hvD
      · exact hadj.elim
      · exact Or.inl ((show v = a from hadj) ▸ ha_CW)
      · exact Or.inr ⟨w, huD, hadj⟩
    have hCW_conn : (W.induce C_W).Connected := by
      have : Nonempty C_W := ⟨⟨a, ha_CW⟩⟩
      have walk_in_CW : ∀ {x y : D}, (B'.induce D).Walk x y →
          ∀ (v : V_W) (hv : v ∈ C_W), x.1 = mkW v →
          (W.induce C_W).Reachable ⟨v, hv⟩ ⟨a, ha_CW⟩ ∨
            ∃ (w : V_W) (hw : w ∈ C_W), y.1 = mkW w ∧
              (W.induce C_W).Reachable ⟨v, hv⟩ ⟨w, hw⟩ := by
        intro x y p'; induction p' with
        | nil => intro v hv hx; exact Or.inr ⟨v, hv, hx, .refl _⟩
        | @cons u z _ hadj _ ih =>
          intro v hv hu
          have hadj' : B'.Adj u.1 z.1 := hadj
          rcases z with ⟨⟨_ | _ | v', _⟩, hzD⟩
          · rw [hu] at hadj'; exact hadj'.elim
          · rw [hu] at hadj'; exact Or.inl (by
              have hva : v = a := hadj'
              rw [show (⟨v, hv⟩ : C_W) = ⟨a, ha_CW⟩ from Subtype.ext hva])
          · have hadj_ind : (W.induce C_W).Adj ⟨v, hv⟩ ⟨v', hzD⟩ := by rw [hu] at hadj'; exact hadj'
            exact (ih v' hzD rfl).elim (fun h => Or.inl (hadj_ind.reachable.trans h))
              (fun ⟨w, hw, hy, h⟩ => Or.inr ⟨w, hw, hy, hadj_ind.reachable.trans h⟩)
      have hreach_a (v : C_W) : (W.induce C_W).Reachable v ⟨a, ha_CW⟩ :=
        (walk_in_CW (hD.1 ⟨mkW v.1, v.2⟩ ⟨mkW a, ha_CW⟩).some v.1 v.2 rfl).elim id
          (fun ⟨w, hw, hy, h⟩ => by
            have hwa : w = a := (hmkW_inj hy).symm
            exact h.trans (by rw [show (⟨w, hw⟩ : C_W) = ⟨a, ha_CW⟩ from Subtype.ext hwa]))
      exact ⟨fun u v => (hreach_a u).trans (hreach_a v).symm⟩
    have hsub : insert q' (insert (mkS s₀) (mkW '' C_W)) ⊆ D := by
      rintro _ (rfl | rfl | ⟨_, hv, rfl⟩) <;> assumption
    have hCW_le := rootedConnectedDomNumber_le_ncard ⟨hCW_conn, hCW_dom⟩ ha_CW
    have hle_D := (attachment_insert_ncard hp s₀ C_W).symm.trans_le
      (Set.ncard_le_ncard hsub (Set.toFinite D))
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
      δ + Fintype.card V_W := by simp only [Fintype.card_fin]; omega
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  let GW := wiredGraph B T assign
  have hGW_deg_portal (i : Fin L) (x : Fin p) : GW.degree (i, .inl x) = δ := by
    rw [wiredGraph_portal_degree B hreg' assign i x, Fintype.card_fin, Fintype.card_fin]; omega
  have hGW_deg_S (i : Fin L) (y : Fin (δ - p)) : GW.degree (i, .inr (.inl y)) = δ := by
    rw [wiredGraph_nonportal_degree B assign i (.inl y)]
    exact attachmentBlock_S_degree hp hpδ W hW a y
  have hGW_deg_a (i : Fin L) : GW.degree (i, .inr (.inr a)) = δ := by
    rw [wiredGraph_nonportal_degree B assign i (.inr a),
      attachmentBlock_a_degree hp hpδ W hW a, hdeg_a]; omega
  have hGW_deg_other (i : Fin L) {v : V_W} (hv : v ≠ a) :
      GW.degree (i, .inr (.inr v)) = W.degree v := by
    rw [wiredGraph_nonportal_degree B assign i (.inr v)]
    exact attachmentBlock_nonroot_degree hp hpδ W hW a hv
  have hGW_min : GW.minDegree = δ := by
    have : Nonempty (Fin L × (Fin p ⊕ Fin (δ - p) ⊕ V_W)) := ⟨(⟨0, by omega⟩, .inl ⟨0, hp⟩)⟩
    refine le_antisymm
      ((GW.minDegree_le_degree (⟨0, by omega⟩, .inl ⟨0, hp⟩)).trans_eq (hGW_deg_portal ⟨0, by omega⟩ ⟨0, hp⟩))
      (SimpleGraph.le_minDegree_of_forall_le_degree GW δ ?_)
    rintro ⟨i, x | y | v⟩
    · exact (hGW_deg_portal i x).ge
    · exact (hGW_deg_S i y).ge
    · exact if hva : v = a then hva ▸ (hGW_deg_a i).ge else (hGW_deg_other i hva).symm ▸ hdeg_other v hva
  have hG_reg : (∀ v : V_W, v ≠ a → W.degree v = δ) → G.IsRegularOfDegree δ := fun hregW u => by
    rw [← e.degree_eq u]
    rcases e u with ⟨i, x | y | v⟩
    · exact hGW_deg_portal i x
    · exact hGW_deg_S i y
    · exact if hva : v = a then hva ▸ hGW_deg_a i else (hGW_deg_other i hva).trans (hregW v hva)
  exact ⟨G, e.connected_iff.mpr (wiredGraph_connected B hT assign),
    by convert e.minDegree_eq.trans hGW_min,
    by rw [connectedDomNumber_eq_of_iso e, lemma2_wiring (by simpa using hL) B hT hreg' assign ⟨0, hp⟩,
      attachment_reduced_rootedConnectedDomNumber hp hpδ W hW a hdeg_a hdeg_other,
      Fintype.card_fin, add_assoc],
    hG_reg⟩

end LinialCounterexamples
