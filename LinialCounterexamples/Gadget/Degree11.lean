module

public import LinialCounterexamples.Gadget.Attachment
public import LinialCounterexamples.Basic.Combinatorics.SimpleGraph.Multigraph

/-! # Section 5.2: The degree-11 gadget (Lemma 7)

Defines the `20`-vertex gadget `W_11` (`gadget11`) with root `a` of degree `2` and all nonroot
degrees `≥ 11`, proves `γ_c(W_11; a) = 5` (**Lemma 7**, `lem:gadget`), and deduces the
counterexample family for `δ = 11` (`m = 31`, `b = 8`, all `L ≥ 2`).
-/

@[expose] public section

namespace LinialCounterexamples

/-- Vertex type of the `20`-vertex degree-11 gadget `W_11`:
`{a, y_1, y_2} ⊔ R (5) ⊔ A_1 (4) ⊔ A_2 (4) ⊔ U_0 (4)`. -/
inductive Gadget11Vertex : Type
  | a
  | y1
  | y2
  | r (i : Fin 5)
  | p (i : Fin 4)
  | q (i : Fin 4)
  | z (i : Fin 4)
  deriving DecidableEq, Fintype

/-- Index sets `I(v) ⊆ {0, 1, 2, 3}` on `R ∪ A_1 ∪ A_2` (empty on `{a, y1, y2} ∪ U_0`). -/
def gadget11Index : Gadget11Vertex → Finset (Fin 4)
  | .r 0 => {0, 1, 2, 3}
  | .r 1 => {0, 1, 2, 3}
  | .r 2 => {0}
  | .r 3 => {3}
  | .r 4 => {1, 2}
  | .p i => {i}
  | .q i => {i}
  | _ => ∅

/-- Clique group index (`0`: `{a, y1, y2}`, `1`: `R`, `2`: `A_1`, `3`: `A_2`, `4`: `U_0`). -/
def gadget11Clique : Gadget11Vertex → Fin 5
  | .a | .y1 | .y2 => 0
  | .r _ => 1
  | .p _ => 2
  | .q _ => 3
  | .z _ => 4

def gadget11IdxBool : Gadget11Vertex → Fin 4 → Bool
  | .r 0, _ | .r 1, _ => true
  | .r 2, i => i == 0
  | .r 3, i => i == 3
  | .r 4, i => i == 1 || i == 2
  | .p j, i | .q j, i => i == j
  | _, _ => false

def gadget11AdjHalf (u v : Gadget11Vertex) : Bool :=
  (gadget11Clique u == gadget11Clique v) ||
    (u == .y1 && (gadget11Clique v == 1 || gadget11Clique v == 2)) ||
    (u == .y2 && (gadget11Clique v == 1 || gadget11Clique v == 3)) ||
    ((gadget11Clique u == 1 || gadget11Clique u == 2 || gadget11Clique u == 3) &&
     (gadget11Clique v == 1 || gadget11Clique v == 2 || gadget11Clique v == 3) &&
     (gadget11Clique u != gadget11Clique v) &&
     ((gadget11IdxBool u 0 && gadget11IdxBool v 0) ||
      (gadget11IdxBool u 1 && gadget11IdxBool v 1) ||
      (gadget11IdxBool u 2 && gadget11IdxBool v 2) ||
      (gadget11IdxBool u 3 && gadget11IdxBool v 3))) ||
    (match u with
      | .z i => (gadget11Clique v == 1 || gadget11Clique v == 2 || gadget11Clique v == 3) &&
          !(gadget11IdxBool v i)
      | _ => false)

def gadget11AdjBool (u v : Gadget11Vertex) : Bool :=
  (u != v) && (gadget11AdjHalf u v || gadget11AdjHalf v u)

/-- Symmetric adjacency predicate of `W_11`. -/
def gadget11AdjRel (u v : Gadget11Vertex) : Prop :=
  gadget11AdjBool u v = true

/-- The `20`-vertex degree-11 gadget `W_11`. -/
def gadget11 : SimpleGraph Gadget11Vertex where
  Adj := gadget11AdjRel
  symm := ⟨fun {u v} h => by simpa [gadget11AdjRel, gadget11AdjBool, bne_comm, Bool.or_comm] using h⟩
  loopless := ⟨fun u h => by simp [gadget11AdjRel, gadget11AdjBool] at h⟩

instance : DecidableRel gadget11.Adj :=
  fun u v => inferInstanceAs (Decidable (gadget11AdjBool u v = true))

theorem gadget11_card : Fintype.card Gadget11Vertex = 20 := by decide

private lemma gadget11IdxBool_iff (v : Gadget11Vertex) (i : Fin 4) :
    gadget11IdxBool v i = true ↔ i ∈ gadget11Index v := by
  rcases v with _ | _ | _ | j | j | j | j
  · simp [gadget11IdxBool, gadget11Index]
  · simp [gadget11IdxBool, gadget11Index]
  · simp [gadget11IdxBool, gadget11Index]
  · fin_cases j <;> fin_cases i <;> decide
  · fin_cases j <;> fin_cases i <;> decide
  · fin_cases j <;> fin_cases i <;> decide
  · simp [gadget11IdxBool, gadget11Index]

theorem gadget11_connected : gadget11.Connected := by
  let _ : Nonempty Gadget11Vertex := ⟨Gadget11Vertex.a⟩
  have hy1_a : gadget11.Adj .y1 .a := by decide
  have hy2_a : gadget11.Adj .y2 .a := by decide
  have hz1_a : gadget11.Reachable (.z 1) .a :=
    (show gadget11.Adj (.z 1) (.r 2) from by decide).reachable.trans
      ((show gadget11.Adj (.r 2) .y1 from by decide).reachable.trans hy1_a.reachable)
  have hreach_a : ∀ x : Gadget11Vertex, gadget11.Reachable x .a := by
    rintro (_ | _ | _ | i | i | i | i)
    · exact .refl _
    · exact hy1_a.reachable
    · exact hy2_a.reachable
    · exact (show gadget11.Adj (.r i) .y1 from by fin_cases i <;> decide).reachable.trans hy1_a.reachable
    · exact (show gadget11.Adj (.p i) .y1 from by fin_cases i <;> decide).reachable.trans hy1_a.reachable
    · exact (show gadget11.Adj (.q i) .y2 from by fin_cases i <;> decide).reachable.trans hy2_a.reachable
    · fin_cases i
      · exact (show gadget11.Adj (.z 0) (.z 1) from by decide).reachable.trans hz1_a
      · exact hz1_a
      · exact (show gadget11.Adj (.z 2) (.z 1) from by decide).reachable.trans hz1_a
      · exact (show gadget11.Adj (.z 3) (.z 1) from by decide).reachable.trans hz1_a
  exact ⟨fun x y => (hreach_a x).trans (hreach_a y).symm⟩

theorem gadget11_degrees :
    gadget11.degree .a = 2 ∧
    gadget11.degree .y1 = 11 ∧
    gadget11.degree .y2 = 11 ∧
    (∀ i : Fin 4, gadget11.degree (.p i) = 11) ∧
    (∀ i : Fin 4, gadget11.degree (.q i) = 11) ∧
    (∀ i : Fin 4, gadget11.degree (.z i) = 11) ∧
    (∀ i : Fin 5, gadget11.degree (.r i) = 10 + (gadget11Index (.r i)).card) ∧
    (∀ x : Gadget11Vertex, x ≠ .a → 11 ≤ gadget11.degree x) := by
  have ha : gadget11.degree .a = 2 := by decide
  have hy1 : gadget11.degree .y1 = 11 := by decide
  have hy2 : gadget11.degree .y2 = 11 := by decide
  have hp : ∀ i : Fin 4, gadget11.degree (.p i) = 11 := by intro i; fin_cases i <;> decide
  have hq : ∀ i : Fin 4, gadget11.degree (.q i) = 11 := by intro i; fin_cases i <;> decide
  have hz : ∀ i : Fin 4, gadget11.degree (.z i) = 11 := by intro i; fin_cases i <;> decide
  have hr : ∀ i : Fin 5, gadget11.degree (.r i) = 10 + (gadget11Index (.r i)).card := by
    intro i; fin_cases i <;> decide
  refine ⟨ha, hy1, hy2, hp, hq, hz, hr, ?_⟩
  rintro (_ | _ | _ | i | i | i | i) hx
  · exact (hx rfl).elim
  · omega
  · omega
  · rw [hr i]; have : 1 ≤ (gadget11Index (.r i)).card := by fin_cases i <;> decide
    omega
  · rw [hp i]
  · rw [hq i]
  · rw [hz i]

/-- Complementary adjacency for `v ∈ R ∪ A_1`: `v q_i ∈ E(W_11) ↔ i ∈ I(v) ↔ v z_i ∉ E(W_11)`. -/
theorem gadget11_complementary_adj {v : Gadget11Vertex}
    (hv : gadget11Clique v = 1 ∨ gadget11Clique v = 2) (i : Fin 4) :
    (gadget11.Adj v (.q i) ↔ i ∈ gadget11Index v) ∧
    (i ∈ gadget11Index v ↔ ¬ gadget11.Adj v (.z i)) := by
  rw [← gadget11IdxBool_iff]
  rcases v with _ | _ | _ | j | j | _ | _ <;> simp [gadget11Clique] at hv
  · fin_cases j <;> fin_cases i <;> decide
  · fin_cases j <;> fin_cases i <;> decide

private def gadget11Swap : Gadget11Vertex → Gadget11Vertex
  | .a => .a | .y1 => .y2 | .y2 => .y1 | .r i => .r i
  | .p i => .q i | .q i => .p i | .z i => .z i

private lemma gadget11Swap_involutive : Function.Involutive gadget11Swap := by
  rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl

private lemma gadget11_swap_adj_bool (u v : Gadget11Vertex) :
    gadget11AdjBool (gadget11Swap u) (gadget11Swap v) = gadget11AdjBool u v := by
  have hhalf (x y : Gadget11Vertex) :
      gadget11AdjHalf (gadget11Swap x) (gadget11Swap y) = gadget11AdjHalf x y := by
    apply Bool.eq_iff_iff.mpr
    cases x <;> cases y <;>
      simp [gadget11AdjHalf, gadget11Swap, gadget11Clique, gadget11IdxBool]
  have hne : (gadget11Swap u != gadget11Swap v) = (u != v) := by
    apply Bool.eq_iff_iff.mpr; simp [gadget11Swap_involutive.injective.eq_iff]
  simp [gadget11AdjBool, hne, hhalf]

private lemma gadget11_swap_adj (u v : Gadget11Vertex) :
    gadget11.Adj (gadget11Swap u) (gadget11Swap v) ↔ gadget11.Adj u v := by
  simp [gadget11, gadget11AdjRel, gadget11_swap_adj_bool]

private lemma gadget11_adj_a_iff (x : Gadget11Vertex) :
    gadget11.Adj .a x ↔ x = .y1 ∨ x = .y2 := by
  rcases x with _ | _ | _ | _ | _ | _ | _ <;>
    simp [gadget11, gadget11AdjRel, gadget11AdjBool, gadget11AdjHalf, gadget11Clique]

private lemma gadget11_adj_y1_iff (x : Gadget11Vertex) :
    gadget11.Adj .y1 x ↔
      x = .a ∨ x = .y2 ∨ gadget11Clique x = 1 ∨ gadget11Clique x = 2 := by
  rcases x with _ | _ | _ | _ | _ | _ | _ <;>
    simp [gadget11, gadget11AdjRel, gadget11AdjBool, gadget11AdjHalf, gadget11Clique]

private lemma gadget11_not_adj_a_qz (i : Fin 4) :
    ¬ gadget11.Adj .a (.q i) ∧ ¬ gadget11.Adj .a (.z i) := by fin_cases i <;> decide

private lemma gadget11_not_adj_y1_qz (i : Fin 4) :
    ¬ gadget11.Adj .y1 (.q i) ∧ ¬ gadget11.Adj .y1 (.z i) := by fin_cases i <;> decide

private lemma gadget11_not_adj_y2_z (i : Fin 4) : ¬ gadget11.Adj .y2 (.z i) := by
  fin_cases i <;> decide

private lemma gadget11_not_adj_q_z (i : Fin 4) : ¬ gadget11.Adj (.q i) (.z i) := by
  fin_cases i <;> decide

private lemma gadget11_nonempty_index_of_clique123 {x : Gadget11Vertex}
    (hx : gadget11Clique x = 1 ∨ gadget11Clique x = 2 ∨ gadget11Clique x = 3) :
    (gadget11Index x).Nonempty := by
  rcases x with _ | _ | _ | j | j | j | _ <;> simp [gadget11Clique] at hx
  · fin_cases j <;> decide
  · exact ⟨j, by simp [gadget11Index]⟩
  · exact ⟨j, by simp [gadget11Index]⟩

private lemma gadget11_not_adj_z_of_mem {x : Gadget11Vertex}
    (hx : gadget11Clique x = 1 ∨ gadget11Clique x = 2 ∨ gadget11Clique x = 3)
    {i : Fin 4} (hi : i ∈ gadget11Index x) :
    ¬ gadget11.Adj x (.z i) := by
  have hib : gadget11IdxBool x i = true := (gadget11IdxBool_iff x i).mpr hi
  rcases x with _ | _ | _ | _ | _ | _ | _ <;> simp [gadget11Clique] at hx <;>
    simp [gadget11, gadget11AdjRel, gadget11AdjBool, gadget11AdjHalf, gadget11Clique, hib]

private def gadget11RA1 : Fin 5 ⊕ Fin 4 → Gadget11Vertex
  | .inl i => .r i | .inr i => .p i

private lemma gadget11_no_compl_RA1 {x₁ x₂ : Gadget11Vertex}
    (h₁ : gadget11Clique x₁ = 1 ∨ gadget11Clique x₁ = 2)
    (h₂ : gadget11Clique x₂ = 1 ∨ gadget11Clique x₂ = 2) :
    ¬ ∀ i : Fin 4,
      (i ∈ gadget11Index x₁ ∨ i ∈ gadget11Index x₂) ∧
      (i ∉ gadget11Index x₁ ∨ i ∉ gadget11Index x₂) := fun hall => by
  have hdec : ∀ a b : Fin 5 ⊕ Fin 4,
      ¬ ∀ i : Fin 4,
        (gadget11IdxBool (gadget11RA1 a) i = true ∨ gadget11IdxBool (gadget11RA1 b) i = true) ∧
        (gadget11IdxBool (gadget11RA1 a) i = false ∨ gadget11IdxBool (gadget11RA1 b) i = false) := by
    decide
  obtain ⟨a, rfl⟩ : ∃ a, gadget11RA1 a = x₁ := by
    rcases x₁ with _ | _ | _ | j | j | _ | _ <;> simp [gadget11Clique] at h₁
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr j, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, gadget11RA1 b = x₂ := by
    rcases x₂ with _ | _ | _ | j | j | _ | _ <;> simp [gadget11Clique] at h₂
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr j, rfl⟩
  exact hdec a b fun i => by
    obtain ⟨h1, h2⟩ := hall i
    exact ⟨h1.imp (gadget11IdxBool_iff _ i).mpr (gadget11IdxBool_iff _ i).mpr,
      h2.imp (Bool.eq_false_iff.mpr ∘ mt (gadget11IdxBool_iff _ i).mp)
        (Bool.eq_false_iff.mpr ∘ mt (gadget11IdxBool_iff _ i).mp)⟩

private lemma ncard_eq_four {α : Type*} [Finite α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set α).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
    Set.ncard_insert_of_notMem (by simp [hbc, hbd]),
    Set.ncard_insert_of_notMem (by simp [hcd]), Set.ncard_singleton]

private lemma first_adj_to_a {C : Set Gadget11Vertex}
    (hC : IsConnectedDominatingSet gadget11 C) (haC : .a ∈ C)
    {s : Gadget11Vertex} (hsC : s ∈ C) (hs_ne_a : s ≠ .a) :
    ∃ v ∈ C, v ≠ s ∧ gadget11.Adj v s := by
  obtain ⟨p, _⟩ := hC.1.exists_isPath ⟨s, hsC⟩ ⟨.a, haC⟩
  cases p with
  | nil => exact (hs_ne_a rfl).elim
  | @cons _ v _ hadj _ =>
    exact ⟨v.1, v.2, fun h => (gadget11.induce C).ne_of_adj hadj (Subtype.ext h.symm), hadj.symm⟩

private lemma gadget11_cds_y1_not_y2 {C : Set Gadget11Vertex}
    (hC : IsConnectedDominatingSet gadget11 C) (haC : .a ∈ C)
    (hy1C : .y1 ∈ C) (hy2_not : .y2 ∉ C) (hle4 : C.ncard ≤ 4) : False := by
  obtain ⟨w, hwC, hw_ne_a, hw_ne_y1⟩ : ∃ w ∈ C, w ≠ .a ∧ w ≠ .y1 := by
    rcases hC.2 (.q 0) with hmem | ⟨w, hwC, hadj⟩
    · exact ⟨.q 0, hmem, by decide, by decide⟩
    · exact ⟨w, hwC, fun h => (gadget11_not_adj_a_qz 0).1 (h ▸ hadj),
        fun h => (gadget11_not_adj_y1_qz 0).1 (h ▸ hadj)⟩
  obtain ⟨p, hp⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨w, hwC⟩
  obtain ⟨x₁, hx₁C, hx₁_clique⟩ : ∃ x₁ ∈ C, gadget11Clique x₁ = 1 ∨ gadget11Clique x₁ = 2 := by
    cases p with
    | nil => exact (hw_ne_a rfl).elim
    | @cons _ u₁ _ hadj₁ p₁ =>
      have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ p₁).mp hp
      have hu₁_eq : u₁.1 = .y1 :=
        ((gadget11_adj_a_iff u₁.1).mp hadj₁).resolve_right fun h => hy2_not (h ▸ u₁.2)
      cases p₁ with
      | nil => exact (hw_ne_y1 hu₁_eq).elim
      | @cons _ u₂ _ hadj₂ p₂ =>
        rcases (gadget11_adj_y1_iff u₂.1).mp (hu₁_eq ▸ hadj₂) with h | h | h | h
        · exact (hp₁.2 ((show u₂ = ⟨.a, haC⟩ from Subtype.ext h) ▸
            List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))).elim
        · exact (hy2_not (h ▸ u₂.2)).elim
        · exact ⟨u₂.1, u₂.2, Or.inl h⟩
        · exact ⟨u₂.1, u₂.2, Or.inr h⟩
  have hx₁_ne_a : x₁ ≠ .a := fun h => by subst h; simp [gadget11Clique] at hx₁_clique
  have hx₁_ne_y1 : x₁ ≠ .y1 := fun h => by subst h; simp [gadget11Clique] at hx₁_clique
  obtain ⟨t, ht_ne_a, ht_ne_y1, ht_ne_x1, hnot_a_t, hnot_y1_t, hnot_x1_t⟩ :
      ∃ t : Gadget11Vertex, t ≠ .a ∧ t ≠ .y1 ∧ t ≠ x₁ ∧
        ¬ gadget11.Adj .a t ∧ ¬ gadget11.Adj .y1 t ∧ ¬ gadget11.Adj x₁ t := by
    have hcomp := gadget11_complementary_adj hx₁_clique 0
    by_cases hq : gadget11.Adj x₁ (.q 0)
    · exact ⟨.z 0, by decide, by decide, fun h => by rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique,
        (gadget11_not_adj_a_qz 0).2, (gadget11_not_adj_y1_qz 0).2, hcomp.2.mp (hcomp.1.mp hq)⟩
    · exact ⟨.q 0, by decide, by decide, fun h => by rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique,
        (gadget11_not_adj_a_qz 0).1, (gadget11_not_adj_y1_qz 0).1, hq⟩
  obtain ⟨x₂, hx₂C, hx₂_ne_a, hx₂_ne_y1, hx₂_ne_x₁⟩ :
      ∃ x₂ ∈ C, x₂ ≠ .a ∧ x₂ ≠ .y1 ∧ x₂ ≠ x₁ := by
    rcases hC.2 t with hmem | ⟨x₂, hx₂C, hadj⟩
    · exact ⟨t, hmem, ht_ne_a, ht_ne_y1, ht_ne_x1⟩
    · exact ⟨x₂, hx₂C, fun h => hnot_a_t (h ▸ hadj), fun h => hnot_y1_t (h ▸ hadj),
        fun h => hnot_x1_t (h ▸ hadj)⟩
  have hsub : ({.a, .y1, x₁, x₂} : Set Gadget11Vertex) ⊆ C := by
    rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  have h4 := ncard_eq_four (by decide : (Gadget11Vertex.a) ≠ .y1) hx₁_ne_a.symm hx₂_ne_a.symm
    hx₁_ne_y1.symm hx₂_ne_y1.symm hx₂_ne_x₁.symm
  have hC_eq : C = {.a, .y1, x₁, x₂} := (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)).symm
  have hnot_mem_C (hx₂_clique : gadget11Clique x₂ = 1 ∨ gadget11Clique x₂ = 2)
      (s : Gadget11Vertex) (h1 : gadget11Clique s ≠ 1) (h2 : gadget11Clique s ≠ 2)
      (ha : s ≠ .a) (hy1 : s ≠ .y1) : s ∉ C := by
    rw [hC_eq]; rintro (rfl | rfl | rfl | rfl)
    · exact ha rfl
    · exact hy1 rfl
    · exact hx₁_clique.elim h1 h2
    · exact hx₂_clique.elim h1 h2
  by_cases hx₂_clique : gadget11Clique x₂ = 1 ∨ gadget11Clique x₂ = 2
  · refine gadget11_no_compl_RA1 hx₁_clique hx₂_clique fun i => ?_
    have hdom_either (s : Gadget11Vertex) (hs_a : ¬ gadget11.Adj .a s) (hs_y1 : ¬ gadget11.Adj .y1 s)
        (hnot_in : s ∉ C) : gadget11.Adj x₁ s ∨ gadget11.Adj x₂ s := by
      rcases hC.2 s with hmem | ⟨u, huC, hadj⟩
      · exact (hnot_in hmem).elim
      · rcases hC_eq ▸ huC with rfl | rfl | rfl | rfl
        · exact (hs_a hadj).elim
        · exact (hs_y1 hadj).elim
        · exact Or.inl hadj
        · exact Or.inr hadj
    exact ⟨(hdom_either (.q i) (gadget11_not_adj_a_qz i).1 (gadget11_not_adj_y1_qz i).1
          (hnot_mem_C hx₂_clique (.q i) (by simp [gadget11Clique]) (by simp [gadget11Clique]) (by simp) (by simp))).imp
        (gadget11_complementary_adj hx₁_clique i).1.mp (gadget11_complementary_adj hx₂_clique i).1.mp,
      (hdom_either (.z i) (gadget11_not_adj_a_qz i).2 (gadget11_not_adj_y1_qz i).2
          (hnot_mem_C hx₂_clique (.z i) (by simp [gadget11Clique]) (by simp [gadget11Clique]) (by simp) (by simp))).imp
        (fun h hm => (gadget11_complementary_adj hx₁_clique i).2.mp hm h)
        (fun h hm => (gadget11_complementary_adj hx₂_clique i).2.mp hm h)⟩
  · have hcontra_qz (s u : Gadget11Vertex)
        (hsa : ¬ gadget11.Adj .a s) (hsy : ¬ gadget11.Adj .y1 s)
        (hua : ¬ gadget11.Adj .a u) (huy : ¬ gadget11.Adj .y1 u)
        (hsu_not : ¬ gadget11.Adj s u) (hu_ne_s : u ≠ s) (hs_ne_a : s ≠ .a)
        (hu_ne : u ≠ .a ∧ u ≠ .y1) (hu_c : gadget11Clique u ≠ 1 ∧ gadget11Clique u ≠ 2)
        (hs_eq : x₂ = s) : gadget11.Adj x₁ s ∧ gadget11.Adj x₁ u := by
      have hx₁_s : gadget11.Adj x₁ s := by
        obtain ⟨v, hvC, hvs, hadj⟩ := first_adj_to_a hC haC (hs_eq ▸ hx₂C) hs_ne_a
        have hv_mem : v ∈ ({.a, .y1, x₁, x₂} : Set Gadget11Vertex) := hC_eq ▸ hvC
        rcases hv_mem with rfl | rfl | rfl | rfl
        · exact (hsa hadj).elim
        · exact (hsy hadj).elim
        · exact hadj
        · exact (hvs hs_eq).elim
      have hu_notC : u ∉ C := by
        rw [hC_eq]; rintro (rfl | rfl | rfl | rfl)
        · exact hu_ne.1 rfl
        · exact hu_ne.2 rfl
        · exact hx₁_clique.elim hu_c.1 hu_c.2
        · exact hu_ne_s hs_eq
      have hx₁_u : gadget11.Adj x₁ u := by
        rcases hC.2 u with hm | ⟨v, hvC, hadj⟩
        · exact (hu_notC hm).elim
        · rcases hC_eq ▸ hvC with rfl | rfl | rfl | rfl
          · exact (hua hadj).elim
          · exact (huy hadj).elim
          · exact hadj
          · exact (hsu_not (hs_eq ▸ hadj)).elim
      exact ⟨hx₁_s, hx₁_u⟩
    rcases x₂ with _ | _ | _ | _ | _ | j | j
    · exact hx₂_ne_a rfl
    · exact hx₂_ne_y1 rfl
    · exact hy2_not hx₂C
    · exact hx₂_clique (Or.inl rfl)
    · exact hx₂_clique (Or.inr rfl)
    · have ⟨h1, h2⟩ := hcontra_qz (.q j) (.z j)
        (gadget11_not_adj_a_qz j).1 (gadget11_not_adj_y1_qz j).1
        (gadget11_not_adj_a_qz j).2 (gadget11_not_adj_y1_qz j).2
        (gadget11_not_adj_q_z j) (by simp) (by simp) ⟨by simp, by simp⟩
        ⟨by simp [gadget11Clique], by simp [gadget11Clique]⟩ rfl
      exact (gadget11_complementary_adj hx₁_clique j).2.mp
        ((gadget11_complementary_adj hx₁_clique j).1.mp h1) h2
    · have ⟨h1, h2⟩ := hcontra_qz (.z j) (.q j)
        (gadget11_not_adj_a_qz j).2 (gadget11_not_adj_y1_qz j).2
        (gadget11_not_adj_a_qz j).1 (gadget11_not_adj_y1_qz j).1
        (fun h => gadget11_not_adj_q_z j h.symm) (by simp) (by simp) ⟨by simp, by simp⟩
        ⟨by simp [gadget11Clique], by simp [gadget11Clique]⟩ rfl
      exact (gadget11_complementary_adj hx₁_clique j).2.mp
        ((gadget11_complementary_adj hx₁_clique j).1.mp h2) h1

/-- **Lemma 7** (`lem:gadget`). The degree-11 gadget satisfies `γ_c(W_11; a) = 5`. -/
theorem lemma7_gadget : rootedConnectedDomNumber gadget11 .a = 5 := by
  refine le_antisymm ?_ ?_
  · let C : Set Gadget11Vertex := {.a, .y1, .y2, .r 2, .r 3}
    have haC : .a ∈ C := by simp [C]
    have hy1_a : gadget11.Adj .y1 .a := by decide
    have hC_conn : (gadget11.induce C).Connected := by
      let _ : Nonempty C := ⟨⟨.a, haC⟩⟩
      have hreach : ∀ x : C, (gadget11.induce C).Reachable x ⟨.a, haC⟩ := by
        rintro ⟨_, rfl | rfl | rfl | rfl | rfl⟩
        · exact .refl _
        · exact (show (gadget11.induce C).Adj ⟨.y1, by simp [C]⟩ ⟨.a, haC⟩ from hy1_a).reachable
        · exact (show (gadget11.induce C).Adj ⟨.y2, by simp [C]⟩ ⟨.a, haC⟩ from
            show gadget11.Adj .y2 .a from by decide).reachable
        · exact (show (gadget11.induce C).Adj ⟨.r 2, by simp [C]⟩ ⟨.y1, by simp [C]⟩ from by decide).reachable.trans
            (show (gadget11.induce C).Adj ⟨.y1, by simp [C]⟩ ⟨.a, haC⟩ from hy1_a).reachable
        · exact (show (gadget11.induce C).Adj ⟨.r 3, by simp [C]⟩ ⟨.y1, by simp [C]⟩ from by decide).reachable.trans
            (show (gadget11.induce C).Adj ⟨.y1, by simp [C]⟩ ⟨.a, haC⟩ from hy1_a).reachable
      exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
    have hC_dom : ∀ w : Gadget11Vertex, w ∈ C ∨ ∃ z ∈ C, gadget11.Adj z w := by
      rintro (_ | _ | _ | i | i | i | i)
      · exact Or.inl (by simp [C])
      · exact Or.inl (by simp [C])
      · exact Or.inl (by simp [C])
      · exact Or.inr ⟨.y1, by simp [C], by fin_cases i <;> decide⟩
      · exact Or.inr ⟨.y1, by simp [C], by fin_cases i <;> decide⟩
      · exact Or.inr ⟨.y2, by simp [C], by fin_cases i <;> decide⟩
      · fin_cases i
        · exact Or.inr ⟨.r 3, by simp [C], by decide⟩
        · exact Or.inr ⟨.r 2, by simp [C], by decide⟩
        · exact Or.inr ⟨.r 2, by simp [C], by decide⟩
        · exact Or.inr ⟨.r 2, by simp [C], by decide⟩
    have hC_card : C.ncard = 5 := by
      simp [C, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    exact (rootedConnectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩ haC).trans_eq hC_card
  · obtain ⟨C, hC, haC, hcard⟩ := exists_min_rooted_cds gadget11_connected .a
    rw [← hcard]; by_contra hlt
    have hle4 : C.ncard ≤ 4 := by omega
    have hy_mem : .y1 ∈ C ∨ .y2 ∈ C := by
      obtain ⟨w, hwC, hw_ne⟩ : ∃ w ∈ C, w ≠ .a := by
        rcases hC.2 (.z 0) with hm | ⟨w, hwC, hadj⟩
        · exact ⟨.z 0, hm, by decide⟩
        · exact ⟨w, hwC, fun h => (gadget11_not_adj_a_qz 0).2 (h ▸ hadj)⟩
      obtain ⟨p, _⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨w, hwC⟩
      cases p with
      | nil => exact (hw_ne rfl).elim
      | @cons _ u₁ _ hadj₁ _ =>
        rcases (gadget11_adj_a_iff u₁.1).mp hadj₁ with h | h
        · exact Or.inl (h ▸ u₁.2)
        · exact Or.inr (h ▸ u₁.2)
    by_cases hy1C : .y1 ∈ C
    · by_cases hy2C : .y2 ∈ C
      · obtain ⟨x, hxC, hx_not⟩ : ∃ x ∈ C, x ∉ ({.a, .y1, .y2} : Set Gadget11Vertex) := by
          rcases hC.2 (.z 0) with hm | ⟨x, hxC, hadj⟩
          · exact ⟨.z 0, hm, by simp⟩
          · exact ⟨x, hxC, by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨fun h => (gadget11_not_adj_a_qz 0).2 (h ▸ hadj),
                fun h => (gadget11_not_adj_y1_qz 0).2 (h ▸ hadj),
                fun h => gadget11_not_adj_y2_z 0 (h ▸ hadj)⟩⟩
        have hsub : ({.a, .y1, .y2, x} : Set Gadget11Vertex) ⊆ C := by
          rintro _ (rfl | rfl | rfl | rfl) <;> assumption
        have hx_ne : x ≠ .a ∧ x ≠ .y1 ∧ x ≠ .y2 := by simpa using hx_not
        have h4 := ncard_eq_four (by decide) (by decide) hx_ne.1.symm
          (by decide) hx_ne.2.1.symm hx_ne.2.2.symm
        have hC_eq : C = {.a, .y1, .y2, x} :=
          (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)).symm
        have hx_clique : gadget11Clique x = 1 ∨ gadget11Clique x = 2 ∨ gadget11Clique x = 3 := by
          rcases x with _ | _ | _ | _ | _ | _ | j
          · exact (hx_ne.1 rfl).elim
          · exact (hx_ne.2.1 rfl).elim
          · exact (hx_ne.2.2 rfl).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · obtain ⟨u, huC, huz, hadj⟩ := first_adj_to_a hC haC hxC (by simp)
            have hu_mem : u ∈ ({.a, .y1, .y2, .z j} : Set Gadget11Vertex) := hC_eq ▸ huC
            rcases hu_mem with rfl | rfl | rfl | rfl
            · exact ((gadget11_not_adj_a_qz j).2 hadj).elim
            · exact ((gadget11_not_adj_y1_qz j).2 hadj).elim
            · exact (gadget11_not_adj_y2_z j hadj).elim
            · exact (huz rfl).elim
        obtain ⟨i, hi⟩ := gadget11_nonempty_index_of_clique123 hx_clique
        rcases hC.2 (.z i) with hm | ⟨u, huC, hadj⟩
        · have hm' : Gadget11Vertex.z i ∈ ({.a, .y1, .y2, x} : Set Gadget11Vertex) := hC_eq ▸ hm
          rcases hm' with h | h | h | h
          · cases h
          · cases h
          · cases h
          · rw [← h] at hx_clique; simp [gadget11Clique] at hx_clique
        · rcases hC_eq ▸ huC with rfl | rfl | rfl | rfl
          · exact (gadget11_not_adj_a_qz i).2 hadj
          · exact (gadget11_not_adj_y1_qz i).2 hadj
          · exact gadget11_not_adj_y2_z i hadj
          · exact gadget11_not_adj_z_of_mem hx_clique hi hadj
      · exact gadget11_cds_y1_not_y2 hC haC hy1C hy2C hle4
    · let eSwap : gadget11 ≃g gadget11 :=
        ⟨⟨gadget11Swap, gadget11Swap, gadget11Swap_involutive, gadget11Swap_involutive⟩,
         gadget11_swap_adj _ _⟩
      exact gadget11_cds_y1_not_y2 ((isConnectedDominatingSet_iff_of_iso eSwap C).mp hC)
        ⟨.a, haC, rfl⟩ ⟨.y2, hy_mem.resolve_left hy1C, rfl⟩
        (by rintro ⟨u, huC, hu⟩
            exact hy1C (eSwap.injective (a₂ := .y1) hu ▸ huC))
        (by simpa [Set.ncard_image_of_injective C eSwap.injective] using hle4)

open Classical in
/-- Section 5.2 family for `δ = 11`: connected graphs on `31L` vertices of minimum degree `11`
with `γ_c = 8L - 2` and `L_max = (1 - 8/31) * (31L) + 2` for every `L ≥ 2`. -/
theorem degree11_minDegree {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * 31)),
      RealizesBlockParams 11 8 31 L G := by
  obtain ⟨G₀, hG₀_conn, hG₀_min, hG₀_cd, _⟩ :=
    lemma5_attachment (δ := 11) (p := 2) (by omega) (by omega)
      gadget11 gadget11_connected .a gadget11_degrees.1 gadget11_degrees.2.2.2.2.2.2.2 hL
      (SimpleGraph.LooplessMultigraph.cycleWiring L)
      (SimpleGraph.LooplessMultigraph.cycleWiring_connected hL)
      (SimpleGraph.LooplessMultigraph.cycleWiring_isRegularOfDegree hL)
  have hcard : Fintype.card (Fin (L * (11 + Fintype.card Gadget11Vertex))) = L * 31 := by
    rw [Fintype.card_fin, gadget11_card]
  exact ⟨G₀.overFin hcard,
    realizesBlockParams_of_iso (by omega) (by omega) hL (by omega) (G₀.overFinIso hcard)
      hG₀_conn (by convert hG₀_min) (by rw [hG₀_cd, lemma7_gadget])⟩

end LinialCounterexamples
