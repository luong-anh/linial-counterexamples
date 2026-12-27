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

theorem gadget9_card : Fintype.card Gadget9Vertex = 14 := by decide

private lemma gadget9_adj_v_a (c : Fin 3) : gadget9.Adj (.v c) .a := by
  fin_cases c <;> decide

private lemma gadget9_adj_t_v (i c : Fin 3) : gadget9.Adj (.t i c) (.v (c + 1)) := by
  fin_cases i <;> fin_cases c <;> decide

theorem gadget9_connected : gadget9.Connected := by
  let _ : Nonempty Gadget9Vertex := ⟨Gadget9Vertex.a⟩
  have hreach_a : ∀ x : Gadget9Vertex, gadget9.Reachable x .a := by
    rintro (_ | _ | c | ⟨i, c⟩)
    · exact .refl _
    · exact (show gadget9.Adj .u (.t 0 0) from by decide).reachable.trans
        ((gadget9_adj_t_v 0 0).reachable.trans (gadget9_adj_v_a 1).reachable)
    · exact (gadget9_adj_v_a c).reachable
    · exact (gadget9_adj_t_v i c).reachable.trans (gadget9_adj_v_a (c + 1)).reachable
  exact ⟨fun x y => (hreach_a x).trans (hreach_a y).symm⟩

theorem gadget9_deg_a : gadget9.degree .a = 3 := by
  decide

theorem gadget9_deg_nonroot (x : Gadget9Vertex) (hx : x ≠ .a) : gadget9.degree x = 9 := by
  rcases x with _ | _ | c | ⟨i, c⟩
  · exact (hx rfl).elim
  · decide
  · fin_cases c <;> decide
  · fin_cases i <;> fin_cases c <;> decide

/-- **Lemma 6** (`lem:gadgetnine`). The degree-9 gadget satisfies `γ_c(W_9; a) = 4`. -/
theorem lemma6_gadgetnine : rootedConnectedDomNumber gadget9 .a = 4 := by
  refine le_antisymm ?_ ?_
  · let C : Set Gadget9Vertex := {.a, .v 0, .v 1, .t 0 2}
    have haC : .a ∈ C := by simp [C]
    have hC_conn : (gadget9.induce C).Connected := by
      let _ : Nonempty C := ⟨⟨.a, haC⟩⟩
      have hreach : ∀ x : C, (gadget9.induce C).Reachable x ⟨.a, haC⟩ := by
        rintro ⟨_, rfl | rfl | rfl | rfl⟩
        · exact .refl _
        · exact (show (gadget9.induce C).Adj ⟨.v 0, by simp [C]⟩ ⟨.a, haC⟩ from
            gadget9_adj_v_a 0).reachable
        · exact (show (gadget9.induce C).Adj ⟨.v 1, by simp [C]⟩ ⟨.a, haC⟩ from
            gadget9_adj_v_a 1).reachable
        · exact (show (gadget9.induce C).Adj ⟨.t 0 2, by simp [C]⟩ ⟨.v 1, by simp [C]⟩ from
            by decide).reachable.trans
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
      simp [C, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    exact (rootedConnectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩ haC).trans_eq hC_card
  · obtain ⟨C, hC, haC, hcard⟩ := exists_min_rooted_cds gadget9_connected .a
    rw [← hcard]; by_contra hlt
    have hadj_a (x : Gadget9Vertex) : gadget9.Adj .a x ↔ ∃ c : Fin 3, x = .v c := by
      rcases x with _ | _ | c | ⟨i, c⟩ <;> simp [gadget9, gadget9Deleted]
    rcases hC.2 .u with huC | ⟨_ | _ | c | ⟨i, d⟩, hzC, hadj⟩
    · obtain ⟨p, hp⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨.u, huC⟩
      cases p with
      | @cons _ x₁ _ hadj₁ p₁ =>
        have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ p₁).mp hp
        obtain ⟨c, hxc⟩ := (hadj_a x₁.1).mp hadj₁
        cases p₁ with
        | nil => cases hxc
        | @cons _ x₂ _ hadj₂ p₂ =>
          have hne_a : x₂.1 ≠ .a := fun h =>
            hp₁.2 ((show x₂ = ⟨.a, haC⟩ from Subtype.ext h) ▸
              List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))
          have hne_x₁ : x₂.1 ≠ x₁.1 := fun h =>
            (gadget9.induce C).ne_of_adj hadj₂ (Subtype.ext h.symm)
          have hne_u : x₂.1 ≠ .u := fun h => by
            have : gadget9.Adj (.v c) .u := by rwa [← hxc, ← h]
            simp [gadget9, gadget9Deleted] at this
          have hx₁_ne_a : x₁.1 ≠ .a := by simp [hxc]
          have hx₁_ne_u : x₁.1 ≠ .u := by simp [hxc]
          have hsub : ({.a, x₁.1, x₂.1, .u} : Set Gadget9Vertex) ⊆ C := by
            rintro _ (rfl | rfl | rfl | rfl) <;> [exact haC; exact x₁.2; exact x₂.2; exact huC]
          have h4 : ({.a, x₁.1, x₂.1, .u} : Set Gadget9Vertex).ncard = 4 := by
            simp [Set.ncard_insert_of_notMem, Set.ncard_singleton,
              hne_a.symm, hne_x₁.symm, hne_u, hx₁_ne_a.symm, hx₁_ne_u]
          have := Set.ncard_le_ncard hsub (Set.toFinite C); omega
    · simp [gadget9, gadget9Deleted] at hadj
    · exact gadget9.irrefl hadj
    · simp [gadget9, gadget9Deleted] at hadj
    · obtain ⟨p, hp⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨.t i d, hzC⟩
      cases p with
      | @cons _ x₁ _ hadj₁ p₁ =>
        have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ p₁).mp hp
        obtain ⟨c, hxc⟩ := (hadj_a x₁.1).mp hadj₁
        have hsub : ({.a, .v c, .t i d} : Set Gadget9Vertex) ⊆ C := by
          rintro _ (rfl | rfl | rfl) <;> [exact haC; exact hxc ▸ x₁.2; exact hzC]
        have hcard3 : ({.a, .v c, .t i d} : Set Gadget9Vertex).ncard = 3 := by
          simp [Set.ncard_insert_of_notMem, Set.ncard_singleton]
        have hC_eq : C = ({.a, .v c, .t i d} : Set Gadget9Vertex) :=
          (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)).symm
        cases p₁ with
        | nil => cases hxc
        | @cons _ x₂ _ hadj₂ p₂ =>
          have hx₂_eq : x₂.1 = .t i d := by
            have hx₂_mem : x₂.1 ∈ ({.a, .v c, .t i d} : Set Gadget9Vertex) := hC_eq ▸ x₂.2
            rcases hx₂_mem with h | h | h
            · exact (hp₁.2 ((show x₂ = ⟨.a, haC⟩ from Subtype.ext h) ▸
                List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))).elim
            · exact ((gadget9.induce C).ne_of_adj hadj₂ (Subtype.ext (hxc.trans h.symm))).elim
            · exact h
          have hcd : c ≠ d := by
            rintro rfl; have : gadget9.Adj (.v c) (.t i c) := by simpa [hxc, hx₂_eq] using hadj₂
            simp [gadget9, gadget9Deleted] at this
          rcases hC.2 (.t i c) with hmem | ⟨z, hzC', hadj_z⟩
          · rcases hC_eq ▸ hmem with h | h | h
            · cases h
            · cases h
            · exact hcd (Gadget9Vertex.t.inj h).2
          · rcases hC_eq ▸ hzC' with rfl | rfl | rfl <;> simp [gadget9, gadget9Deleted] at hadj_z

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
  have hcard : Fintype.card (Fin (L * (9 + Fintype.card Gadget9Vertex))) = L * 23 := by
    rw [Fintype.card_fin, gadget9_card]
  let e := G₀.overFinIso hcard
  exact ⟨G₀.overFin hcard,
    realizesBlockParams_of_iso (by omega) (by omega) hL (by omega) e hG₀_conn
      (by convert hG₀_min) (by rw [hG₀_cd, lemma6_gadgetnine]),
    isRegularOfDegree_of_iso e (hG₀_reg_imp gadget9_deg_nonroot)⟩

end LinialCounterexamples
