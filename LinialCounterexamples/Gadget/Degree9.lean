module

public import LinialCounterexamples.Gadget.Attachment
public import LinialCounterexamples.Basic.Combinatorics.SimpleGraph.Multigraph

/-! # Section 5.1: The regular degree-9 gadget (Lemma 6)

Defines the `14`-vertex `9`-regular-nonroot gadget `W_9` (`gadget9`) with root `a` of degree
`3`, proves `γ_c(W_9; a) = 4` (**Lemma 6**, `lem:gadgetnine`), and deduces the `9`-regular
counterexample family (`m = 23`, `b = 7`, even `L ≥ 2`).
-/

@[expose] public section

namespace LinialCounterexamples

/-- Vertex type of the `14`-vertex degree-9 gadget `W_9`: `{a, u} ⊔ {v_c} ⊔ {t_{i,c}}`. -/
inductive Gadget9Vertex : Type
  | a
  | u
  | v (c : Fin 3)
  | t (i c : Fin 3)
  deriving DecidableEq, Fintype

/-- Deleted edges of `W_9` from `K_{14}`:
(1) all edges at `a` except `a v_c`;
(2) `u v_c`;
(3) `v_c t_{i,c}`;
(4) all edges inside each triple `T_i = {t_{i,1}, t_{i,2}, t_{i,3}}`. -/
def gadget9Deleted : Gadget9Vertex → Gadget9Vertex → Bool
  | .a, .a => true
  | .a, .u => true
  | .u, .a => true
  | .a, .t _ _ => true
  | .t _ _, .a => true
  | .u, .v _ => true
  | .v _, .u => true
  | .v c₁, .t _ c₂ => c₁ == c₂
  | .t _ c₂, .v c₁ => c₁ == c₂
  | .t i₁ _, .t i₂ _ => i₁ == i₂
  | x, y => x == y

theorem gadget9Deleted_symm : ∀ x y : Gadget9Vertex, gadget9Deleted x y = gadget9Deleted y x := by
  decide

/-- The `14`-vertex degree-9 gadget `W_9`. -/
def gadget9 : SimpleGraph Gadget9Vertex where
  Adj x y := x ≠ y ∧ gadget9Deleted x y = false
  symm := ⟨fun {x y} ⟨hne, hdel⟩ => ⟨hne.symm, gadget9Deleted_symm x y ▸ hdel⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance : DecidableRel gadget9.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ gadget9Deleted x y = false))

private def gadget9Equiv : Gadget9Vertex ≃ Unit ⊕ Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) where
  toFun
    | .a => .inl ()
    | .u => .inr (.inl ())
    | .v c => .inr (.inr (.inl c))
    | .t i c => .inr (.inr (.inr (i, c)))
  invFun
    | .inl () => .a
    | .inr (.inl ()) => .u
    | .inr (.inr (.inl c)) => .v c
    | .inr (.inr (.inr (i, c))) => .t i c
  left_inv := by rintro (_ | _ | c | ⟨i, c⟩) <;> rfl
  right_inv := by rintro (_ | _ | c | ⟨i, c⟩) <;> rfl

theorem gadget9_card : Fintype.card Gadget9Vertex = 14 := by
  rw [Fintype.card_congr gadget9Equiv]
  decide

private lemma gadget9_adj_v_a (c : Fin 3) : gadget9.Adj (.v c) .a := by
  fin_cases c <;> decide

private lemma gadget9_adj_t_v (i c : Fin 3) : gadget9.Adj (.t i c) (.v (c + 1)) := by
  fin_cases i <;> fin_cases c <;> decide

theorem gadget9_connected : gadget9.Connected := by
  let _ : Nonempty Gadget9Vertex := ⟨Gadget9Vertex.a⟩
  have hreach_a : ∀ x : Gadget9Vertex, gadget9.Reachable x .a := by
    rintro (_ | _ | c | ⟨i, c⟩)
    · exact SimpleGraph.Reachable.refl Gadget9Vertex.a
    · exact (show gadget9.Adj .u (.t 0 0) from by decide).reachable.trans
        ((gadget9_adj_t_v 0 0).reachable.trans (gadget9_adj_v_a 1).reachable)
    · exact (gadget9_adj_v_a c).reachable
    · exact (gadget9_adj_t_v i c).reachable.trans (gadget9_adj_v_a (c + 1)).reachable
  exact ⟨fun x y => (hreach_a x).trans (hreach_a y).symm⟩

private lemma gadget9_degree_eq_filter_card (x : Gadget9Vertex) :
    gadget9.degree x =
      (Finset.univ.filter (fun s : Unit ⊕ Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) =>
        decide (gadget9.Adj x (gadget9Equiv.symm s)))).card := by
  rw [← gadget9.card_neighborFinset_eq_degree, ← Fintype.card_coe (gadget9.neighborFinset x)]
  have hcongr :
      Fintype.card (gadget9.neighborFinset x) =
        Fintype.card { s : Unit ⊕ Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 3) //
          gadget9.Adj x (gadget9Equiv.symm s) } :=
    Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ => ⟨gadget9Equiv y, by
          simpa [gadget9Equiv.symm_apply_apply] using (gadget9.mem_neighborFinset x y).mp hy⟩
        invFun := fun ⟨s, hs⟩ => ⟨gadget9Equiv.symm s, (gadget9.mem_neighborFinset _ _).mpr hs⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext (gadget9Equiv.symm_apply_apply y)
        right_inv := fun ⟨s, _⟩ => Subtype.ext (gadget9Equiv.apply_symm_apply s) }
  rw [hcongr, Fintype.card_subtype]
  rfl

theorem gadget9_deg_a : gadget9.degree .a = 3 := by
  rw [gadget9_degree_eq_filter_card]
  decide

theorem gadget9_deg_nonroot (x : Gadget9Vertex) (hx : x ≠ .a) : gadget9.degree x = 9 := by
  rw [gadget9_degree_eq_filter_card]
  rcases x with _ | _ | c | ⟨i, c⟩
  · exact False.elim (hx rfl)
  · decide
  · fin_cases c <;> decide
  · fin_cases i <;> fin_cases c <;> decide

private lemma gadget9_adj_a_iff (x : Gadget9Vertex) :
    gadget9.Adj .a x ↔ ∃ c : Fin 3, x = .v c := by
  rcases x with _ | _ | c | ⟨i, c⟩
  · simp
  · simp [gadget9, gadget9Deleted]
  · exact ⟨fun _ => ⟨c, rfl⟩, fun _ => (gadget9_adj_v_a c).symm⟩
  · simp [gadget9, gadget9Deleted]

private lemma gadget9_not_adj_v_u (c : Fin 3) : ¬ gadget9.Adj (.v c) .u := by
  simp [gadget9, gadget9Deleted]

private lemma gadget9_not_adj_v_t (i c : Fin 3) : ¬ gadget9.Adj (.v c) (.t i c) := by
  simp [gadget9, gadget9Deleted]

private lemma gadget9_not_adj_t_t (i d c : Fin 3) : ¬ gadget9.Adj (.t i d) (.t i c) := by
  simp [gadget9, gadget9Deleted]

/-- **Lemma 6** (`lem:gadgetnine`). The degree-9 gadget satisfies `γ_c(W_9; a) = 4`. -/
theorem lemma6_gadgetnine : rootedConnectedDomNumber gadget9 .a = 4 := by
  refine le_antisymm ?_ ?_
  · let C : Set Gadget9Vertex := {.a, .v 0, .v 1, .t 0 2}
    have haC : .a ∈ C := by simp [C]
    have hC_conn : (gadget9.induce C).Connected := by
      let _ : Nonempty C := ⟨⟨.a, haC⟩⟩
      have hreach : ∀ x : C, (gadget9.induce C).Reachable x ⟨.a, haC⟩ := by
        rintro ⟨x, hx⟩
        rcases hx with rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact (show (gadget9.induce C).Adj ⟨.v 0, by simp [C]⟩ ⟨.a, haC⟩ from
            gadget9_adj_v_a 0).reachable
        · exact (show (gadget9.induce C).Adj ⟨.v 1, by simp [C]⟩ ⟨.a, haC⟩ from
            gadget9_adj_v_a 1).reachable
        · exact (show (gadget9.induce C).Adj ⟨.t 0 2, by simp [C]⟩ ⟨.v 1, by simp [C]⟩ from
            by exact (show gadget9.Adj (.t 0 2) (.v 1) from by decide)).reachable.trans
            (show (gadget9.induce C).Adj ⟨.v 1, by simp [C]⟩ ⟨.a, haC⟩ from
              gadget9_adj_v_a 1).reachable
      exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
    have hC_dom : ∀ w : Gadget9Vertex, w ∈ C ∨ ∃ z ∈ C, gadget9.Adj z w := by
      rintro (_ | _ | c | ⟨i, c⟩)
      · exact Or.inl haC
      · exact Or.inr ⟨.t 0 2, by simp [C], by decide⟩
      · exact Or.inr ⟨.a, haC, by fin_cases c <;> decide⟩
      · fin_cases c
        · exact Or.inr ⟨.v 1, by simp [C], by fin_cases i <;> decide⟩
        · exact Or.inr ⟨.v 0, by simp [C], by fin_cases i <;> decide⟩
        · exact Or.inr ⟨.v 0, by simp [C], by fin_cases i <;> decide⟩
    have hC_card : C.ncard = 4 := by
      dsimp only [C]
      rw [Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton]
    calc rootedConnectedDomNumber gadget9 .a
      _ ≤ C.ncard := rootedConnectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩ haC
      _ = 4 := hC_card
  · obtain ⟨C, hC, haC, hcard⟩ := exists_min_rooted_cds gadget9_connected .a
    rw [← hcard]
    by_contra hlt
    have hle3 : C.ncard ≤ 3 := by omega
    have hu_dom : .u ∈ C ∨ ∃ i d : Fin 3, .t i d ∈ C := by
      rcases hC.2 .u with huC | ⟨z, hzC, hadj⟩
      · exact Or.inl huC
      · rcases z with _ | _ | c | ⟨i, d⟩
        · simp [gadget9, gadget9Deleted] at hadj
        · exact False.elim (gadget9.irrefl hadj)
        · exact False.elim (gadget9_not_adj_v_u c hadj)
        · exact Or.inr ⟨i, d, hzC⟩
    rcases hu_dom with huC | ⟨i, d, htC⟩
    · obtain ⟨p, hp⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨.u, huC⟩
      cases p with
      | @cons _ x₁ _ hadj₁ p₁ =>
        have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ p₁).mp hp
        have hx₁_v : ∃ c : Fin 3, x₁.1 = .v c := (gadget9_adj_a_iff x₁.1).mp hadj₁
        obtain ⟨c, hxc⟩ := hx₁_v
        cases p₁ with
        | nil => cases hxc
        | @cons _ x₂ _ hadj₂ p₂ =>
          have hadj₂' : gadget9.Adj (.v c) x₂.1 := hxc ▸ hadj₂
          have hx₂_ne_a : x₂ ≠ ⟨.a, haC⟩ := fun h =>
            hp₁.2 (h ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))
          have hx₂_ne_x₁ : x₂ ≠ x₁ := ((gadget9.induce C).ne_of_adj hadj₂).symm
          have hx₂_ne_u : x₂ ≠ ⟨.u, huC⟩ := by
            intro h
            have h' : x₂.1 = .u := congrArg Subtype.val h
            rw [h'] at hadj₂'
            exact gadget9_not_adj_v_u c hadj₂'
          have hx₁_ne_a : x₁ ≠ ⟨.a, haC⟩ := ((gadget9.induce C).ne_of_adj hadj₁).symm
          have hx₁_ne_u : x₁ ≠ ⟨.u, huC⟩ := fun h => by
            have h' : x₁.1 = .u := congrArg Subtype.val h
            rw [hxc] at h'
            cases h'
          have ha_ne_u : (⟨.a, haC⟩ : C) ≠ ⟨.u, huC⟩ := by intro h; cases h
          have hsub : ({.a, x₁.1, x₂.1, .u} : Set Gadget9Vertex) ⊆ C := by
            rintro w (rfl | rfl | rfl | rfl)
            · exact haC
            · exact x₁.2
            · exact x₂.2
            · exact huC
          have h4 : ({.a, x₁.1, x₂.1, .u} : Set Gadget9Vertex).ncard = 4 := by
            rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
              Set.ncard_insert_of_notMem, Set.ncard_singleton]
            · exact fun h => hx₂_ne_u (Subtype.ext h)
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun h => hx₂_ne_x₁ (Subtype.ext h.symm), fun h => hx₁_ne_u (Subtype.ext h)⟩
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun h => hx₁_ne_a (Subtype.ext h.symm),
                fun h => hx₂_ne_a (Subtype.ext h.symm), fun h => ha_ne_u (Subtype.ext h)⟩
          have := Set.ncard_le_ncard hsub (Set.toFinite C)
          omega
    · obtain ⟨p, hp⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨.t i d, htC⟩
      cases p with
      | @cons _ x₁ _ hadj₁ p₁ =>
        have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ p₁).mp hp
        obtain ⟨c, hxc⟩ := (gadget9_adj_a_iff x₁.1).mp hadj₁
        have hvC : .v c ∈ C := hxc ▸ x₁.2
        have hsub : ({.a, .v c, .t i d} : Set Gadget9Vertex) ⊆ C := by
          rintro w (rfl | rfl | rfl)
          · exact haC
          · exact hvC
          · exact htC
        have hcard3 : ({.a, .v c, .t i d} : Set Gadget9Vertex).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
            Set.ncard_singleton]
        have hC_eq : C = ({.a, .v c, .t i d} : Set Gadget9Vertex) :=
          (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)).symm
        cases p₁ with
        | nil => cases hxc
        | @cons _ x₂ _ hadj₂ p₂ =>
          have hx₂_ne_a : x₂ ≠ ⟨.a, haC⟩ := fun h =>
            hp₁.2 (h ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))
          have hx₂_ne_x₁ : x₂ ≠ x₁ := ((gadget9.induce C).ne_of_adj hadj₂).symm
          have hx₂_mem : x₂.1 ∈ ({.a, .v c, .t i d} : Set Gadget9Vertex) := hC_eq ▸ x₂.2
          have hx₂_eq : x₂.1 = .t i d := by
            rcases hx₂_mem with h | h | h
            · exact False.elim (hx₂_ne_a (Subtype.ext h))
            · exact False.elim (hx₂_ne_x₁ (Subtype.ext (h.trans hxc.symm)))
            · exact h
          have hadj_vt : gadget9.Adj (.v c) (.t i d) := by
            simpa [hxc, hx₂_eq] using hadj₂
          have hcd : c ≠ d := by
            intro h
            subst h
            exact gadget9_not_adj_v_t i c hadj_vt
          rcases hC.2 (.t i c) with hmem | ⟨z, hzC, hadj_z⟩
          · rw [hC_eq] at hmem
            rcases hmem with h | h | h
            · cases h
            · cases h
            · exact hcd (Gadget9Vertex.t.inj h).2
          · rw [hC_eq] at hzC
            rcases hzC with rfl | rfl | rfl
            · simp [gadget9, gadget9Deleted] at hadj_z
            · exact gadget9_not_adj_v_t i c hadj_z
            · exact gadget9_not_adj_t_t i d c hadj_z

private lemma iso_degree_eq' {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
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

open Classical in
/-- Section 5.1 family for `δ = 9`: `9`-regular connected graphs on `23L` vertices with
`γ_c = 7L - 2` and `L_max = (1 - 7/23) * (23L) + 2` for every even `L ≥ 2`. -/
theorem degree9_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 9 7 23 L G ∧ G.IsRegularOfDegree 9 := by
  obtain ⟨G₀, hG₀_conn, hG₀_min, hG₀_cd, hG₀_reg_imp⟩ :=
    lemma5_attachment (δ := 9) (p := 3) (by omega) (by omega)
      gadget9 gadget9_connected .a gadget9_deg_a (fun v hv => (gadget9_deg_nonroot v hv).ge) hL
      (SimpleGraph.LooplessMultigraph.cubicWiring L hEven)
      (SimpleGraph.LooplessMultigraph.cubicWiring_connected hL hEven)
      (SimpleGraph.LooplessMultigraph.cubicWiring_isRegularOfDegree hL hEven)
  have hG₀_reg : G₀.IsRegularOfDegree 9 := hG₀_reg_imp gadget9_deg_nonroot
  have hcard : Fintype.card (Fin (L * (9 + Fintype.card Gadget9Vertex))) = L * 23 := by
    rw [Fintype.card_fin, gadget9_card]
  let G := G₀.overFin hcard
  let e := G₀.overFinIso hcard
  have hG_conn : G.Connected := e.connected_iff.mp hG₀_conn
  have hG_min : G.minDegree = 9 := by
    have heq := e.minDegree_eq
    exact (by convert heq.symm.trans hG₀_min)
  have hG_cd : connectedDomNumber G = 7 * L - 2 := by
    rw [← connectedDomNumber_eq_of_iso e, hG₀_cd, lemma6_gadgetnine]
  have hG_max : (maxLeaves G : ℝ) = (1 - (7 : ℝ) / (23 : ℝ)) * ((L * 23 : ℕ) : ℝ) + 2 := by
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by rw [Fintype.card_fin]; omega) hG_conn
    rw [Fintype.card_fin, hG_cd] at hmax
    have hle1 : 7 * L - 2 ≤ L * 23 := by omega
    have hle2 : 2 ≤ 7 * L := by omega
    rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    ring
  have hG_reg : G.IsRegularOfDegree 9 := by
    intro v
    have hdeg := iso_degree_eq' e (e.symm v)
    rw [e.apply_symm_apply] at hdeg
    exact hdeg.symm.trans (hG₀_reg (e.symm v))
  exact ⟨G, ⟨hG_conn, hG_min, hG_cd, hG_max⟩, hG_reg⟩

end LinialCounterexamples
