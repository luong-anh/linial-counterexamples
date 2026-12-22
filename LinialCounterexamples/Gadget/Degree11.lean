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

/-- Symmetric adjacency predicate of `W_11` before irreflexivity. -/
def gadget11AdjRel : Gadget11Vertex → Gadget11Vertex → Prop
  | u, v =>
    u ≠ v ∧
    (gadget11Clique u = gadget11Clique v ∨
      (u = .y1 ∧ (gadget11Clique v = 1 ∨ gadget11Clique v = 2)) ∨
      (v = .y1 ∧ (gadget11Clique u = 1 ∨ gadget11Clique u = 2)) ∨
      (u = .y2 ∧ (gadget11Clique v = 1 ∨ gadget11Clique v = 3)) ∨
      (v = .y2 ∧ (gadget11Clique u = 1 ∨ gadget11Clique u = 3)) ∨
      ((gadget11Clique u = 1 ∨ gadget11Clique u = 2 ∨ gadget11Clique u = 3) ∧
       (gadget11Clique v = 1 ∨ gadget11Clique v = 2 ∨ gadget11Clique v = 3) ∧
       gadget11Clique u ≠ gadget11Clique v ∧
       (gadget11Index u ∩ gadget11Index v).Nonempty) ∨
      (∃ i : Fin 4, u = .z i ∧
        (gadget11Clique v = 1 ∨ gadget11Clique v = 2 ∨ gadget11Clique v = 3) ∧
        i ∉ gadget11Index v) ∨
      (∃ i : Fin 4, v = .z i ∧
        (gadget11Clique u = 1 ∨ gadget11Clique u = 2 ∨ gadget11Clique u = 3) ∧
        i ∉ gadget11Index u))

/-- The `20`-vertex degree-11 gadget `W_11`. -/
def gadget11 : SimpleGraph Gadget11Vertex where
  Adj := gadget11AdjRel
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h.2.1, h.1, h.2.2.1.symm, by simpa [Finset.inter_comm] using h.2.2.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private def gadget11Equiv :
    Gadget11Vertex ≃ Fin 3 ⊕ Fin 5 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4 where
  toFun
    | .a => .inl 0
    | .y1 => .inl 1
    | .y2 => .inl 2
    | .r i => .inr (.inl i)
    | .p i => .inr (.inr (.inl i))
    | .q i => .inr (.inr (.inr (.inl i)))
    | .z i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl 0 => .a
    | .inl 1 => .y1
    | .inl 2 => .y2
    | .inr (.inl i) => .r i
    | .inr (.inr (.inl i)) => .p i
    | .inr (.inr (.inr (.inl i))) => .q i
    | .inr (.inr (.inr (.inr i))) => .z i
  left_inv := by rintro (_ | _ | _ | i | i | i | i) <;> rfl
  right_inv := by
    rintro (a | b | c | d | e)
    · fin_cases a <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl

open Classical in
theorem gadget11_card : Fintype.card Gadget11Vertex = 20 := by
  rw [Fintype.card_congr gadget11Equiv]
  decide

private def gadget11IdxBool : Gadget11Vertex → Fin 4 → Bool
  | .r 0, _ => true
  | .r 1, _ => true
  | .r 2, i => i == 0
  | .r 3, i => i == 3
  | .r 4, i => i == 1 || i == 2
  | .p j, i => i == j
  | .q j, i => i == j
  | _, _ => false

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

private lemma gadget11_inter_nonempty_iff (u v : Gadget11Vertex) :
    (gadget11Index u ∩ gadget11Index v).Nonempty ↔
      ((gadget11IdxBool u 0 = true ∧ gadget11IdxBool v 0 = true) ∨
       (gadget11IdxBool u 1 = true ∧ gadget11IdxBool v 1 = true) ∨
       (gadget11IdxBool u 2 = true ∧ gadget11IdxBool v 2 = true) ∨
       (gadget11IdxBool u 3 = true ∧ gadget11IdxBool v 3 = true)) := by
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_inter, ← gadget11IdxBool_iff, ← gadget11IdxBool_iff] at hi
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  · rintro (⟨h0, h0'⟩ | ⟨h1, h1'⟩ | ⟨h2, h2'⟩ | ⟨h3, h3'⟩)
    · exact ⟨0, Finset.mem_inter.mpr ⟨(gadget11IdxBool_iff _ _).mp h0, (gadget11IdxBool_iff _ _).mp h0'⟩⟩
    · exact ⟨1, Finset.mem_inter.mpr ⟨(gadget11IdxBool_iff _ _).mp h1, (gadget11IdxBool_iff _ _).mp h1'⟩⟩
    · exact ⟨2, Finset.mem_inter.mpr ⟨(gadget11IdxBool_iff _ _).mp h2, (gadget11IdxBool_iff _ _).mp h2'⟩⟩
    · exact ⟨3, Finset.mem_inter.mpr ⟨(gadget11IdxBool_iff _ _).mp h3, (gadget11IdxBool_iff _ _).mp h3'⟩⟩

private def gadget11AdjBool (u v : Gadget11Vertex) : Bool :=
  (u != v) &&
  ((gadget11Clique u == gadget11Clique v) ||
    (u == .y1 && (gadget11Clique v == 1 || gadget11Clique v == 2)) ||
    (v == .y1 && (gadget11Clique u == 1 || gadget11Clique u == 2)) ||
    (u == .y2 && (gadget11Clique v == 1 || gadget11Clique v == 3)) ||
    (v == .y2 && (gadget11Clique u == 1 || gadget11Clique u == 3)) ||
    ((gadget11Clique u == 1 || gadget11Clique u == 2 || gadget11Clique u == 3) &&
     (gadget11Clique v == 1 || gadget11Clique v == 2 || gadget11Clique v == 3) &&
     (gadget11Clique u != gadget11Clique v) &&
     ((gadget11IdxBool u 0 && gadget11IdxBool v 0) ||
      (gadget11IdxBool u 1 && gadget11IdxBool v 1) ||
      (gadget11IdxBool u 2 && gadget11IdxBool v 2) ||
      (gadget11IdxBool u 3 && gadget11IdxBool v 3))) ||
    (match u with
      | .z i =>
        (gadget11Clique v == 1 || gadget11Clique v == 2 || gadget11Clique v == 3) &&
        !(gadget11IdxBool v i)
      | _ => false) ||
    (match v with
      | .z i =>
        (gadget11Clique u == 1 || gadget11Clique u == 2 || gadget11Clique u == 3) &&
        !(gadget11IdxBool u i)
      | _ => false))

private lemma gadget11_z_exists_iff (u v : Gadget11Vertex) :
    (∃ i : Fin 4, u = .z i ∧
      (gadget11Clique v = 1 ∨ gadget11Clique v = 2 ∨ gadget11Clique v = 3) ∧
      i ∉ gadget11Index v) ↔
    (match u with
      | .z i =>
        (gadget11Clique v == 1 || gadget11Clique v == 2 || gadget11Clique v == 3) &&
        !(gadget11IdxBool v i)
      | _ => false) = true := by
  rcases u with _ | _ | _ | j | j | j | j
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [Gadget11Vertex.z.injEq, exists_eq_left', Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', ← gadget11IdxBool_iff, Bool.eq_false_iff, ne_eq, or_assoc]

private lemma gadget11_adj_iff_bool (u v : Gadget11Vertex) :
    gadget11.Adj u v ↔ gadget11AdjBool u v = true := by
  change gadget11AdjRel u v ↔ gadget11AdjBool u v = true
  unfold gadget11AdjRel gadget11AdjBool
  rw [Bool.and_eq_true, bne_iff_ne]
  refine and_congr Iff.rfl ?_
  rw [gadget11_inter_nonempty_iff, gadget11_z_exists_iff u v, gadget11_z_exists_iff v u]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, or_assoc, and_assoc]

theorem gadget11_connected : gadget11.Connected := by
  let _ : Nonempty Gadget11Vertex := ⟨Gadget11Vertex.a⟩
  have hy1_a : gadget11.Adj .y1 .a := (gadget11_adj_iff_bool _ _).mpr (by decide)
  have hy2_a : gadget11.Adj .y2 .a := (gadget11_adj_iff_bool _ _).mpr (by decide)
  have hr2_y1 : gadget11.Adj (.r 2) .y1 := (gadget11_adj_iff_bool _ _).mpr (by decide)
  have hz1_r2 : gadget11.Adj (.z 1) (.r 2) := (gadget11_adj_iff_bool _ _).mpr (by decide)
  have hreach_a : ∀ x : Gadget11Vertex, gadget11.Reachable x .a := by
    rintro (_ | _ | _ | i | i | i | i)
    · exact SimpleGraph.Reachable.refl Gadget11Vertex.a
    · exact hy1_a.reachable
    · exact hy2_a.reachable
    · have hi : gadget11.Adj (.r i) .y1 :=
        (gadget11_adj_iff_bool _ _).mpr (by fin_cases i <;> decide)
      exact hi.reachable.trans hy1_a.reachable
    · have hi : gadget11.Adj (.p i) .y1 :=
        (gadget11_adj_iff_bool _ _).mpr (by fin_cases i <;> decide)
      exact hi.reachable.trans hy1_a.reachable
    · have hi : gadget11.Adj (.q i) .y2 :=
        (gadget11_adj_iff_bool _ _).mpr (by fin_cases i <;> decide)
      exact hi.reachable.trans hy2_a.reachable
    · fin_cases i
      · exact ((gadget11_adj_iff_bool (.z 0) (.z 1)).mpr (by decide)).reachable.trans
          (hz1_r2.reachable.trans (hr2_y1.reachable.trans hy1_a.reachable))
      · exact hz1_r2.reachable.trans (hr2_y1.reachable.trans hy1_a.reachable)
      · exact ((gadget11_adj_iff_bool (.z 2) (.z 1)).mpr (by decide)).reachable.trans
          (hz1_r2.reachable.trans (hr2_y1.reachable.trans hy1_a.reachable))
      · exact ((gadget11_adj_iff_bool (.z 3) (.z 1)).mpr (by decide)).reachable.trans
          (hz1_r2.reachable.trans (hr2_y1.reachable.trans hy1_a.reachable))
  exact ⟨fun x y => (hreach_a x).trans (hreach_a y).symm⟩

private lemma gadget11_degree_eq_filter_card [DecidableRel gadget11.Adj] (x : Gadget11Vertex) :
    gadget11.degree x =
      (Finset.univ.filter (fun s : Fin 3 ⊕ Fin 5 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4 =>
        gadget11AdjBool x (gadget11Equiv.symm s))).card := by
  rw [← gadget11.card_neighborFinset_eq_degree, ← Fintype.card_coe (gadget11.neighborFinset x)]
  have hcongr :
      Fintype.card (gadget11.neighborFinset x) =
        Fintype.card { s : Fin 3 ⊕ Fin 5 ⊕ Fin 4 ⊕ Fin 4 ⊕ Fin 4 //
          gadget11AdjBool x (gadget11Equiv.symm s) = true } :=
    Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ => ⟨gadget11Equiv y, by
          rw [← gadget11_adj_iff_bool, gadget11Equiv.symm_apply_apply]
          exact (gadget11.mem_neighborFinset x y).mp hy⟩
        invFun := fun ⟨s, hs⟩ => ⟨gadget11Equiv.symm s,
          (gadget11.mem_neighborFinset _ _).mpr ((gadget11_adj_iff_bool _ _).mpr hs)⟩
        left_inv := fun ⟨y, _⟩ => Subtype.ext (gadget11Equiv.symm_apply_apply y)
        right_inv := fun ⟨s, _⟩ => Subtype.ext (gadget11Equiv.apply_symm_apply s) }
  rw [hcongr, Fintype.card_subtype]

open Classical in
theorem gadget11_degrees :
    gadget11.degree .a = 2 ∧
    gadget11.degree .y1 = 11 ∧
    gadget11.degree .y2 = 11 ∧
    (∀ i : Fin 4, gadget11.degree (.p i) = 11) ∧
    (∀ i : Fin 4, gadget11.degree (.q i) = 11) ∧
    (∀ i : Fin 4, gadget11.degree (.z i) = 11) ∧
    (∀ i : Fin 5, gadget11.degree (.r i) = 10 + (gadget11Index (.r i)).card) ∧
    (∀ x : Gadget11Vertex, x ≠ .a → 11 ≤ gadget11.degree x) := by
  have ha : gadget11.degree .a = 2 := by
    rw [gadget11_degree_eq_filter_card]; decide
  have hy1 : gadget11.degree .y1 = 11 := by
    rw [gadget11_degree_eq_filter_card]; decide
  have hy2 : gadget11.degree .y2 = 11 := by
    rw [gadget11_degree_eq_filter_card]; decide
  have hp : ∀ i : Fin 4, gadget11.degree (.p i) = 11 := by
    intro i; rw [gadget11_degree_eq_filter_card]; fin_cases i <;> decide
  have hq : ∀ i : Fin 4, gadget11.degree (.q i) = 11 := by
    intro i; rw [gadget11_degree_eq_filter_card]; fin_cases i <;> decide
  have hz : ∀ i : Fin 4, gadget11.degree (.z i) = 11 := by
    intro i; rw [gadget11_degree_eq_filter_card]; fin_cases i <;> decide
  have hr : ∀ i : Fin 5, gadget11.degree (.r i) = 10 + (gadget11Index (.r i)).card := by
    intro i
    rw [gadget11_degree_eq_filter_card]
    fin_cases i <;> decide
  refine ⟨ha, hy1, hy2, hp, hq, hz, hr, ?_⟩
  rintro (_ | _ | _ | i | i | i | i) hx
  · exact False.elim (hx rfl)
  · omega
  · omega
  · rw [hr i]
    have hcard : 1 ≤ (gadget11Index (.r i)).card := by fin_cases i <;> decide
    omega
  · rw [hp i]
  · rw [hq i]
  · rw [hz i]

/-- Complementary adjacency for `v ∈ R ∪ A_1`: `v q_i ∈ E(W_11) ↔ i ∈ I(v) ↔ v z_i ∉ E(W_11)`. -/
theorem gadget11_complementary_adj {v : Gadget11Vertex}
    (hv : gadget11Clique v = 1 ∨ gadget11Clique v = 2) (i : Fin 4) :
    (gadget11.Adj v (.q i) ↔ i ∈ gadget11Index v) ∧
    (i ∈ gadget11Index v ↔ ¬ gadget11.Adj v (.z i)) := by
  rw [gadget11_adj_iff_bool, gadget11_adj_iff_bool, ← gadget11IdxBool_iff]
  rcases v with _ | _ | _ | j | j | j | j
  · simp [gadget11Clique] at hv
  · simp [gadget11Clique] at hv
  · simp [gadget11Clique] at hv
  · fin_cases j <;> fin_cases i <;> decide
  · fin_cases j <;> fin_cases i <;> decide
  · simp [gadget11Clique] at hv
  · simp [gadget11Clique] at hv

private def gadget11Swap : Gadget11Vertex → Gadget11Vertex
  | .a => .a
  | .y1 => .y2
  | .y2 => .y1
  | .r i => .r i
  | .p i => .q i
  | .q i => .p i
  | .z i => .z i

private lemma gadget11Swap_involutive : Function.Involutive gadget11Swap := by
  rintro (_ | _ | _ | i | i | i | i) <;> rfl

private lemma gadget11Swap_injective : Function.Injective gadget11Swap :=
  gadget11Swap_involutive.injective

private lemma gadget11Index_swap (v : Gadget11Vertex) :
    gadget11Index (gadget11Swap v) = gadget11Index v := by
  rcases v with _ | _ | _ | j | j | j | j <;> rfl

private lemma gadget11Clique_swap_eq_iff (u v : Gadget11Vertex) :
    gadget11Clique (gadget11Swap u) = gadget11Clique (gadget11Swap v) ↔
      gadget11Clique u = gadget11Clique v := by
  rcases u with _ | _ | _ | j | j | j | j <;>
    rcases v with _ | _ | _ | k | k | k | k <;>
    simp [gadget11Swap, gadget11Clique]

private lemma gadget11Clique_swap_one (v : Gadget11Vertex) :
    gadget11Clique (gadget11Swap v) = 1 ↔ gadget11Clique v = 1 := by
  rcases v with _ | _ | _ | j | j | j | j <;> simp [gadget11Swap, gadget11Clique]

private lemma gadget11Clique_swap_two (v : Gadget11Vertex) :
    gadget11Clique (gadget11Swap v) = 2 ↔ gadget11Clique v = 3 := by
  rcases v with _ | _ | _ | j | j | j | j <;> simp [gadget11Swap, gadget11Clique]

private lemma gadget11Clique_swap_three (v : Gadget11Vertex) :
    gadget11Clique (gadget11Swap v) = 3 ↔ gadget11Clique v = 2 := by
  rcases v with _ | _ | _ | j | j | j | j <;> simp [gadget11Swap, gadget11Clique]

private lemma gadget11Swap_eq_y1 (v : Gadget11Vertex) :
    gadget11Swap v = .y1 ↔ v = .y2 := by
  rcases v with _ | _ | _ | j | j | j | j <;> simp [gadget11Swap]

private lemma gadget11Swap_eq_y2 (v : Gadget11Vertex) :
    gadget11Swap v = .y2 ↔ v = .y1 := by
  rcases v with _ | _ | _ | j | j | j | j <;> simp [gadget11Swap]

private lemma gadget11Swap_eq_z (v : Gadget11Vertex) (i : Fin 4) :
    gadget11Swap v = .z i ↔ v = .z i := by
  rcases v with _ | _ | _ | j | j | j | j <;> simp [gadget11Swap]

private lemma gadget11_swap_adj_imp (u v : Gadget11Vertex) :
    gadget11.Adj u v → gadget11.Adj (gadget11Swap u) (gadget11Swap v) := by
  change gadget11AdjRel u v → gadget11AdjRel (gadget11Swap u) (gadget11Swap v)
  rintro ⟨hne, h⟩
  refine ⟨gadget11Swap_injective.ne hne, ?_⟩
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl ((gadget11Clique_swap_eq_iff u v).mpr h)
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨(gadget11Swap_eq_y2 u).mpr h.1, ?_⟩)))
    rcases h.2 with h1 | h2
    · exact Or.inl ((gadget11Clique_swap_one v).mpr h1)
    · exact Or.inr ((gadget11Clique_swap_three v).mpr h2)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(gadget11Swap_eq_y2 v).mpr h.1, ?_⟩))))
    rcases h.2 with h1 | h2
    · exact Or.inl ((gadget11Clique_swap_one u).mpr h1)
    · exact Or.inr ((gadget11Clique_swap_three u).mpr h2)
  · refine Or.inr (Or.inl ⟨(gadget11Swap_eq_y1 u).mpr h.1, ?_⟩)
    rcases h.2 with h1 | h3
    · exact Or.inl ((gadget11Clique_swap_one v).mpr h1)
    · exact Or.inr ((gadget11Clique_swap_two v).mpr h3)
  · refine Or.inr (Or.inr (Or.inl ⟨(gadget11Swap_eq_y1 v).mpr h.1, ?_⟩))
    rcases h.2 with h1 | h3
    · exact Or.inl ((gadget11Clique_swap_one u).mpr h1)
    · exact Or.inr ((gadget11Clique_swap_two u).mpr h3)
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)))))
    · rcases h.1 with h1 | h2 | h3
      · exact Or.inl ((gadget11Clique_swap_one u).mpr h1)
      · exact Or.inr (Or.inr ((gadget11Clique_swap_three u).mpr h2))
      · exact Or.inr (Or.inl ((gadget11Clique_swap_two u).mpr h3))
    · rcases h.2.1 with h1 | h2 | h3
      · exact Or.inl ((gadget11Clique_swap_one v).mpr h1)
      · exact Or.inr (Or.inr ((gadget11Clique_swap_three v).mpr h2))
      · exact Or.inr (Or.inl ((gadget11Clique_swap_two v).mpr h3))
    · exact mt (gadget11Clique_swap_eq_iff u v).mp h.2.2.1
    · rw [gadget11Index_swap, gadget11Index_swap]
      exact h.2.2.2
  · obtain ⟨i, hi, hc, hnot⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, (gadget11Swap_eq_z u i).mpr hi, ?_, ?_⟩))))))
    · rcases hc with h1 | h2 | h3
      · exact Or.inl ((gadget11Clique_swap_one v).mpr h1)
      · exact Or.inr (Or.inr ((gadget11Clique_swap_three v).mpr h2))
      · exact Or.inr (Or.inl ((gadget11Clique_swap_two v).mpr h3))
    · rwa [gadget11Index_swap]
  · obtain ⟨i, hi, hc, hnot⟩ := h
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, (gadget11Swap_eq_z v i).mpr hi, ?_, ?_⟩))))))
    · rcases hc with h1 | h2 | h3
      · exact Or.inl ((gadget11Clique_swap_one u).mpr h1)
      · exact Or.inr (Or.inr ((gadget11Clique_swap_three u).mpr h2))
      · exact Or.inr (Or.inl ((gadget11Clique_swap_two u).mpr h3))
    · rwa [gadget11Index_swap]

private lemma gadget11_swap_adj (u v : Gadget11Vertex) :
    gadget11.Adj (gadget11Swap u) (gadget11Swap v) ↔ gadget11.Adj u v :=
  ⟨fun h => by
      have h' := gadget11_swap_adj_imp _ _ h
      rwa [gadget11Swap_involutive u, gadget11Swap_involutive v] at h',
   gadget11_swap_adj_imp u v⟩

private lemma gadget11_adj_a_iff (x : Gadget11Vertex) :
    gadget11.Adj .a x ↔ x = .y1 ∨ x = .y2 := by
  rw [gadget11_adj_iff_bool]
  rcases x with _ | _ | _ | j | j | j | j <;> simp [gadget11AdjBool, gadget11Clique]

private lemma gadget11_adj_y1_iff (x : Gadget11Vertex) :
    gadget11.Adj .y1 x ↔
      x = .a ∨ x = .y2 ∨ gadget11Clique x = 1 ∨ gadget11Clique x = 2 := by
  rw [gadget11_adj_iff_bool]
  rcases x with _ | _ | _ | j | j | j | j <;> simp [gadget11AdjBool, gadget11Clique]

private lemma gadget11_not_adj_a_qz (i : Fin 4) :
    ¬ gadget11.Adj .a (.q i) ∧ ¬ gadget11.Adj .a (.z i) := by
  rw [gadget11_adj_iff_bool, gadget11_adj_iff_bool]
  fin_cases i <;> decide

private lemma gadget11_not_adj_y1_qz (i : Fin 4) :
    ¬ gadget11.Adj .y1 (.q i) ∧ ¬ gadget11.Adj .y1 (.z i) := by
  rw [gadget11_adj_iff_bool, gadget11_adj_iff_bool]
  fin_cases i <;> decide

private lemma gadget11_not_adj_y2_z (i : Fin 4) :
    ¬ gadget11.Adj .y2 (.z i) := by
  rw [gadget11_adj_iff_bool]
  fin_cases i <;> decide

private lemma gadget11_not_adj_q_z (i : Fin 4) :
    ¬ gadget11.Adj (.q i) (.z i) := by
  rw [gadget11_adj_iff_bool]
  fin_cases i <;> decide

private lemma gadget11_nonempty_index_of_clique123 {x : Gadget11Vertex}
    (hx : gadget11Clique x = 1 ∨ gadget11Clique x = 2 ∨ gadget11Clique x = 3) :
    (gadget11Index x).Nonempty := by
  rcases x with _ | _ | _ | j | j | j | j
  · simp [gadget11Clique] at hx
  · simp [gadget11Clique] at hx
  · simp [gadget11Clique] at hx
  · fin_cases j <;> decide
  · exact ⟨j, by simp [gadget11Index]⟩
  · exact ⟨j, by simp [gadget11Index]⟩
  · simp [gadget11Clique] at hx

private lemma gadget11_not_adj_z_of_mem {x : Gadget11Vertex}
    (hx : gadget11Clique x = 1 ∨ gadget11Clique x = 2 ∨ gadget11Clique x = 3)
    {i : Fin 4} (hi : i ∈ gadget11Index x) :
    ¬ gadget11.Adj x (.z i) := by
  rw [gadget11_adj_iff_bool]
  have hib : gadget11IdxBool x i = true := (gadget11IdxBool_iff x i).mpr hi
  rcases x with _ | _ | _ | j | j | j | j
  · simp [gadget11Clique] at hx
  · simp [gadget11Clique] at hx
  · simp [gadget11Clique] at hx
  · simp [gadget11AdjBool, gadget11Clique, hib]
  · simp [gadget11AdjBool, gadget11Clique, hib]
  · simp [gadget11AdjBool, gadget11Clique, hib]
  · simp [gadget11Clique] at hx

private def gadget11RA1 : Fin 5 ⊕ Fin 4 → Gadget11Vertex
  | .inl i => .r i
  | .inr i => .p i

private lemma gadget11_no_compl_RA1 {x₁ x₂ : Gadget11Vertex}
    (h₁ : gadget11Clique x₁ = 1 ∨ gadget11Clique x₁ = 2)
    (h₂ : gadget11Clique x₂ = 1 ∨ gadget11Clique x₂ = 2) :
    ¬ ∀ i : Fin 4,
      (i ∈ gadget11Index x₁ ∨ i ∈ gadget11Index x₂) ∧
      (i ∉ gadget11Index x₁ ∨ i ∉ gadget11Index x₂) := by
  intro hall
  have hdec : ∀ a b : Fin 5 ⊕ Fin 4,
      ¬ ∀ i : Fin 4,
        (gadget11IdxBool (gadget11RA1 a) i = true ∨ gadget11IdxBool (gadget11RA1 b) i = true) ∧
        (gadget11IdxBool (gadget11RA1 a) i = false ∨ gadget11IdxBool (gadget11RA1 b) i = false) := by
    decide
  have hx₁ : ∃ a : Fin 5 ⊕ Fin 4, gadget11RA1 a = x₁ := by
    rcases x₁ with _ | _ | _ | j | j | j | j <;> simp [gadget11Clique] at h₁
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr j, rfl⟩
  have hx₂ : ∃ b : Fin 5 ⊕ Fin 4, gadget11RA1 b = x₂ := by
    rcases x₂ with _ | _ | _ | j | j | j | j <;> simp [gadget11Clique] at h₂
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr j, rfl⟩
  obtain ⟨a, rfl⟩ := hx₁
  obtain ⟨b, rfl⟩ := hx₂
  refine hdec a b fun i => ?_
  have hi := hall i
  simp only [← gadget11IdxBool_iff, Bool.eq_false_iff, ne_eq] at hi ⊢
  exact hi

private lemma gadget11_cds_y1_not_y2 {C : Set Gadget11Vertex}
    (hC : IsConnectedDominatingSet gadget11 C) (haC : .a ∈ C)
    (hy1C : .y1 ∈ C) (hy2_not : .y2 ∉ C) (hle4 : C.ncard ≤ 4) : False := by
  have hex_other : ∃ w ∈ C, w ≠ .a ∧ w ≠ .y1 := by
    rcases hC.2 (.q 0) with hmem | ⟨w, hwC, hadj⟩
    · exact ⟨.q 0, hmem, by decide, by decide⟩
    · refine ⟨w, hwC, ?_, ?_⟩
      · rintro rfl; exact (gadget11_not_adj_a_qz 0).1 hadj
      · rintro rfl; exact (gadget11_not_adj_y1_qz 0).1 hadj
  obtain ⟨w, hwC, hw_ne_a, hw_ne_y1⟩ := hex_other
  obtain ⟨p, hp⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨w, hwC⟩
  have hex_x₁ : ∃ x₁ ∈ C, gadget11Clique x₁ = 1 ∨ gadget11Clique x₁ = 2 := by
    cases p with
    | nil => exact False.elim (hw_ne_a rfl)
    | @cons _ u₁ _ hadj₁ p₁ =>
      have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ p₁).mp hp
      have hu₁_eq : u₁.1 = .y1 := by
        rcases (gadget11_adj_a_iff u₁.1).mp hadj₁ with h | h
        · exact h
        · exact False.elim (hy2_not (h ▸ u₁.2))
      cases p₁ with
      | nil => exact False.elim (hw_ne_y1 hu₁_eq)
      | @cons _ u₂ _ hadj₂ p₂ =>
        have hu₂_ne_a : u₂ ≠ ⟨.a, haC⟩ := fun h =>
          hp₁.2 (h ▸ List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support p₂))
        have hu₂_ne_u₁ : u₂ ≠ u₁ := ((gadget11.induce C).ne_of_adj hadj₂).symm
        have hadj_y1 : gadget11.Adj .y1 u₂.1 := hu₁_eq ▸ hadj₂
        rcases (gadget11_adj_y1_iff u₂.1).mp hadj_y1 with h | h | h | h
        · exact False.elim (hu₂_ne_a (Subtype.ext h))
        · exact False.elim (hy2_not (h ▸ u₂.2))
        · exact ⟨u₂.1, u₂.2, Or.inl h⟩
        · exact ⟨u₂.1, u₂.2, Or.inr h⟩
  obtain ⟨x₁, hx₁C, hx₁_clique⟩ := hex_x₁
  have hx₁_ne_a : x₁ ≠ .a := by intro h; rw [h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique
  have hx₁_ne_y1 : x₁ ≠ .y1 := by intro h; rw [h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique
  have hex_x₂ : ∃ x₂ ∈ C, x₂ ∉ ({.a, .y1, x₁} : Set Gadget11Vertex) := by
    have h1 := (gadget11_complementary_adj hx₁_clique 0).1
    by_cases hadj_q : gadget11.Adj x₁ (.q 0)
    · have hnot_z : ¬ gadget11.Adj x₁ (.z 0) :=
        (gadget11_complementary_adj hx₁_clique 0).2.mp (h1.mp hadj_q)
      rcases hC.2 (.z 0) with hmem | ⟨x₂, hx₂C, hadj_x₂⟩
      · refine ⟨.z 0, hmem, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨by decide, by decide, fun h => by rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique⟩
      · refine ⟨x₂, hx₂C, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact (gadget11_not_adj_a_qz 0).2 hadj_x₂
        · rintro rfl; exact (gadget11_not_adj_y1_qz 0).2 hadj_x₂
        · rintro rfl; exact hnot_z hadj_x₂
    · rcases hC.2 (.q 0) with hmem | ⟨x₂, hx₂C, hadj_x₂⟩
      · refine ⟨.q 0, hmem, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨by decide, by decide, fun h => by rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique⟩
      · refine ⟨x₂, hx₂C, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact (gadget11_not_adj_a_qz 0).1 hadj_x₂
        · rintro rfl; exact (gadget11_not_adj_y1_qz 0).1 hadj_x₂
        · rintro rfl; exact hadj_q hadj_x₂
  obtain ⟨x₂, hx₂C, hx₂_not⟩ := hex_x₂
  have hsub : ({.a, .y1, x₁, x₂} : Set Gadget11Vertex) ⊆ C := by
    rintro v (rfl | rfl | rfl | rfl)
    · exact haC
    · exact hy1C
    · exact hx₁C
    · exact hx₂C
  have hx₂_ne_a : x₂ ≠ .a := fun h => hx₂_not (by simp [h])
  have hx₂_ne_y1 : x₂ ≠ .y1 := fun h => hx₂_not (by simp [h])
  have hx₂_ne_x₁ : x₂ ≠ x₁ := fun h => hx₂_not (by simp [h])
  have h4 : ({.a, .y1, x₁, x₂} : Set Gadget11Vertex).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · exact hx₂_ne_x₁.symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hx₁_ne_y1.symm, hx₂_ne_y1.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by decide, hx₁_ne_a.symm, hx₂_ne_a.symm⟩
  have hC_eq : C = ({.a, .y1, x₁, x₂} : Set Gadget11Vertex) :=
    (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)).symm
  by_cases hx₂_clique : gadget11Clique x₂ = 1 ∨ gadget11Clique x₂ = 2
  · refine gadget11_no_compl_RA1 hx₁_clique hx₂_clique fun i => ?_
    have hqi : ∃ u ∈ C, gadget11.Adj u (.q i) := by
      rcases hC.2 (.q i) with hmem | ⟨u, huC, hadj⟩
      · rw [hC_eq] at hmem
        rcases hmem with h | h | h | h
        · cases h
        · cases h
        · rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique
        · rw [← h] at hx₂_clique; simp [gadget11Clique] at hx₂_clique
      · exact ⟨u, huC, hadj⟩
    have hzi : ∃ u ∈ C, gadget11.Adj u (.z i) := by
      rcases hC.2 (.z i) with hmem | ⟨u, huC, hadj⟩
      · rw [hC_eq] at hmem
        rcases hmem with h | h | h | h
        · cases h
        · cases h
        · rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique
        · rw [← h] at hx₂_clique; simp [gadget11Clique] at hx₂_clique
      · exact ⟨u, huC, hadj⟩
    constructor
    · obtain ⟨u, huC, hadj⟩ := hqi
      rw [hC_eq] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact False.elim ((gadget11_not_adj_a_qz i).1 hadj)
      · exact False.elim ((gadget11_not_adj_y1_qz i).1 hadj)
      · exact Or.inl ((gadget11_complementary_adj hx₁_clique i).1.mp hadj)
      · exact Or.inr ((gadget11_complementary_adj hx₂_clique i).1.mp hadj)
    · obtain ⟨u, huC, hadj⟩ := hzi
      rw [hC_eq] at huC
      rcases huC with rfl | rfl | rfl | rfl
      · exact False.elim ((gadget11_not_adj_a_qz i).2 hadj)
      · exact False.elim ((gadget11_not_adj_y1_qz i).2 hadj)
      · exact Or.inl fun hmem => (gadget11_complementary_adj hx₁_clique i).2.mp hmem hadj
      · exact Or.inr fun hmem => (gadget11_complementary_adj hx₂_clique i).2.mp hmem hadj
  · have hx₂_qz : ∃ i : Fin 4, x₂ = .q i ∨ x₂ = .z i := by
      rcases x₂ with _ | _ | _ | j | j | j | j
      · exact False.elim (hx₂_ne_a rfl)
      · exact False.elim (hx₂_ne_y1 rfl)
      · exact False.elim (hy2_not hx₂C)
      · exact False.elim (hx₂_clique (Or.inl rfl))
      · exact False.elim (hx₂_clique (Or.inr rfl))
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
    obtain ⟨i, rfl | rfl⟩ := hx₂_qz
    · obtain ⟨p', _⟩ := hC.1.exists_isPath ⟨.q i, hx₂C⟩ ⟨.a, haC⟩
      have hadj_x₁_q : gadget11.Adj x₁ (.q i) := by
        cases p' with
        | @cons _ u _ hadj _ =>
          have hu_ne : u ≠ ⟨.q i, hx₂C⟩ := ((gadget11.induce C).ne_of_adj hadj).symm
          have hadj' : gadget11.Adj u.1 (.q i) := hadj.symm
          have huC : u.1 ∈ ({.a, .y1, x₁, .q i} : Set Gadget11Vertex) := hC_eq ▸ u.2
          rcases huC with h | h | h | h
          · exact False.elim ((gadget11_not_adj_a_qz i).1 (h ▸ hadj'))
          · exact False.elim ((gadget11_not_adj_y1_qz i).1 (h ▸ hadj'))
          · exact h ▸ hadj'
          · exact False.elim (hu_ne (Subtype.ext h))
      have hadj_x₁_z : gadget11.Adj x₁ (.z i) := by
        rcases hC.2 (.z i) with hmem | ⟨u, huC, hadj⟩
        · rw [hC_eq] at hmem
          rcases hmem with h | h | h | h
          · cases h
          · cases h
          · rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique
          · cases h
        · rw [hC_eq] at huC
          rcases huC with rfl | rfl | rfl | rfl
          · exact False.elim ((gadget11_not_adj_a_qz i).2 hadj)
          · exact False.elim ((gadget11_not_adj_y1_qz i).2 hadj)
          · exact hadj
          · exact False.elim (gadget11_not_adj_q_z i hadj)
      exact (gadget11_complementary_adj hx₁_clique i).2.mp
        ((gadget11_complementary_adj hx₁_clique i).1.mp hadj_x₁_q) hadj_x₁_z
    · obtain ⟨p', _⟩ := hC.1.exists_isPath ⟨.z i, hx₂C⟩ ⟨.a, haC⟩
      have hadj_x₁_z : gadget11.Adj x₁ (.z i) := by
        cases p' with
        | @cons _ u _ hadj _ =>
          have hu_ne : u ≠ ⟨.z i, hx₂C⟩ := ((gadget11.induce C).ne_of_adj hadj).symm
          have hadj' : gadget11.Adj u.1 (.z i) := hadj.symm
          have huC : u.1 ∈ ({.a, .y1, x₁, .z i} : Set Gadget11Vertex) := hC_eq ▸ u.2
          rcases huC with h | h | h | h
          · exact False.elim ((gadget11_not_adj_a_qz i).2 (h ▸ hadj'))
          · exact False.elim ((gadget11_not_adj_y1_qz i).2 (h ▸ hadj'))
          · exact h ▸ hadj'
          · exact False.elim (hu_ne (Subtype.ext h))
      have hadj_x₁_q : gadget11.Adj x₁ (.q i) := by
        rcases hC.2 (.q i) with hmem | ⟨u, huC, hadj⟩
        · rw [hC_eq] at hmem
          rcases hmem with h | h | h | h
          · cases h
          · cases h
          · rw [← h] at hx₁_clique; simp [gadget11Clique] at hx₁_clique
          · cases h
        · rw [hC_eq] at huC
          rcases huC with rfl | rfl | rfl | rfl
          · exact False.elim ((gadget11_not_adj_a_qz i).1 hadj)
          · exact False.elim ((gadget11_not_adj_y1_qz i).1 hadj)
          · exact hadj
          · exact False.elim (gadget11_not_adj_q_z i hadj.symm)
      exact (gadget11_complementary_adj hx₁_clique i).2.mp
        ((gadget11_complementary_adj hx₁_clique i).1.mp hadj_x₁_q) hadj_x₁_z

/-- **Lemma 7** (`lem:gadget`). The degree-11 gadget satisfies `γ_c(W_11; a) = 5`. -/
theorem lemma7_gadget : rootedConnectedDomNumber gadget11 .a = 5 := by
  refine le_antisymm ?_ ?_
  · let C : Set Gadget11Vertex := {.a, .y1, .y2, .r 2, .r 3}
    have haC : .a ∈ C := by simp [C]
    have hC_conn : (gadget11.induce C).Connected := by
      let _ : Nonempty C := ⟨⟨.a, haC⟩⟩
      have hy1_a : gadget11.Adj .y1 .a := (gadget11_adj_iff_bool _ _).mpr (by decide)
      have hy2_a : gadget11.Adj .y2 .a := (gadget11_adj_iff_bool _ _).mpr (by decide)
      have hr2_y1 : gadget11.Adj (.r 2) .y1 := (gadget11_adj_iff_bool _ _).mpr (by decide)
      have hr3_y1 : gadget11.Adj (.r 3) .y1 := (gadget11_adj_iff_bool _ _).mpr (by decide)
      have hreach : ∀ x : C, (gadget11.induce C).Reachable x ⟨.a, haC⟩ := by
        rintro ⟨x, hx⟩
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact (show (gadget11.induce C).Adj ⟨.y1, by simp [C]⟩ ⟨.a, haC⟩ from hy1_a).reachable
        · exact (show (gadget11.induce C).Adj ⟨.y2, by simp [C]⟩ ⟨.a, haC⟩ from hy2_a).reachable
        · exact (show (gadget11.induce C).Adj ⟨.r 2, by simp [C]⟩ ⟨.y1, by simp [C]⟩ from hr2_y1).reachable.trans
            (show (gadget11.induce C).Adj ⟨.y1, by simp [C]⟩ ⟨.a, haC⟩ from hy1_a).reachable
        · exact (show (gadget11.induce C).Adj ⟨.r 3, by simp [C]⟩ ⟨.y1, by simp [C]⟩ from hr3_y1).reachable.trans
            (show (gadget11.induce C).Adj ⟨.y1, by simp [C]⟩ ⟨.a, haC⟩ from hy1_a).reachable
      exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
    have hC_dom : ∀ w : Gadget11Vertex, w ∈ C ∨ ∃ z ∈ C, gadget11.Adj z w := by
      rintro (_ | _ | _ | i | i | i | i)
      · exact Or.inl (by simp [C])
      · exact Or.inl (by simp [C])
      · exact Or.inl (by simp [C])
      · exact Or.inr ⟨.y1, by simp [C],
          (gadget11_adj_iff_bool _ _).mpr (by fin_cases i <;> decide)⟩
      · exact Or.inr ⟨.y1, by simp [C],
          (gadget11_adj_iff_bool _ _).mpr (by fin_cases i <;> decide)⟩
      · exact Or.inr ⟨.y2, by simp [C],
          (gadget11_adj_iff_bool _ _).mpr (by fin_cases i <;> decide)⟩
      · fin_cases i
        · exact Or.inr ⟨.r 3, by simp [C], (gadget11_adj_iff_bool _ _).mpr (by decide)⟩
        · exact Or.inr ⟨.r 2, by simp [C], (gadget11_adj_iff_bool _ _).mpr (by decide)⟩
        · exact Or.inr ⟨.r 2, by simp [C], (gadget11_adj_iff_bool _ _).mpr (by decide)⟩
        · exact Or.inr ⟨.r 2, by simp [C], (gadget11_adj_iff_bool _ _).mpr (by decide)⟩
    have hC_card : C.ncard = 5 := by
      dsimp only [C]
      rw [Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp),
        Set.ncard_singleton]
    calc rootedConnectedDomNumber gadget11 .a
      _ ≤ C.ncard := rootedConnectedDomNumber_le_ncard ⟨hC_conn, hC_dom⟩ haC
      _ = 5 := hC_card
  · obtain ⟨C, hC, haC, hcard⟩ := exists_min_rooted_cds gadget11_connected .a
    rw [← hcard]
    by_contra hlt
    have hle4 : C.ncard ≤ 4 := by omega
    have hy_mem : .y1 ∈ C ∨ .y2 ∈ C := by
      have hex_ne : ∃ w ∈ C, w ≠ .a := by
        rcases hC.2 (.z 0) with hmem | ⟨w, hwC, hadj⟩
        · exact ⟨.z 0, hmem, by decide⟩
        · refine ⟨w, hwC, ?_⟩
          rintro rfl
          exact (gadget11_not_adj_a_qz 0).2 hadj
      obtain ⟨w, hwC, hw_ne⟩ := hex_ne
      obtain ⟨p, _⟩ := hC.1.exists_isPath ⟨.a, haC⟩ ⟨w, hwC⟩
      cases p with
      | nil => exact False.elim (hw_ne rfl)
      | @cons _ u₁ _ hadj₁ _ =>
        rcases (gadget11_adj_a_iff u₁.1).mp hadj₁ with h | h
        · exact Or.inl (h ▸ u₁.2)
        · exact Or.inr (h ▸ u₁.2)
    by_cases hy1C : .y1 ∈ C
    · by_cases hy2C : .y2 ∈ C
      · have hex_x : ∃ x ∈ C, x ∉ ({.a, .y1, .y2} : Set Gadget11Vertex) := by
          rcases hC.2 (.z 0) with hmem | ⟨x, hxC, hadj⟩
          · refine ⟨.z 0, hmem, by simp⟩
          · refine ⟨x, hxC, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨?_, ?_, ?_⟩
            · rintro rfl; exact (gadget11_not_adj_a_qz 0).2 hadj
            · rintro rfl; exact (gadget11_not_adj_y1_qz 0).2 hadj
            · rintro rfl; exact gadget11_not_adj_y2_z 0 hadj
        obtain ⟨x, hxC, hx_not⟩ := hex_x
        have hsub : ({.a, .y1, .y2, x} : Set Gadget11Vertex) ⊆ C := by
          rintro v (rfl | rfl | rfl | rfl)
          · exact haC
          · exact hy1C
          · exact hy2C
          · exact hxC
        have hx_ne_a : x ≠ .a := fun h => hx_not (by simp [h])
        have hx_ne_y1 : x ≠ .y1 := fun h => hx_not (by simp [h])
        have hx_ne_y2 : x ≠ .y2 := fun h => hx_not (by simp [h])
        have h4 : ({.a, .y1, .y2, x} : Set Gadget11Vertex).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
            Set.ncard_insert_of_notMem, Set.ncard_singleton]
          · exact hx_ne_y2.symm
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨by decide, hx_ne_y1.symm⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨by decide, by decide, hx_ne_a.symm⟩
        have hC_eq : C = ({.a, .y1, .y2, x} : Set Gadget11Vertex) :=
          (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite C)).symm
        have hx_clique : gadget11Clique x = 1 ∨ gadget11Clique x = 2 ∨ gadget11Clique x = 3 := by
          rcases x with _ | _ | _ | j | j | j | j
          · exact False.elim (hx_ne_a rfl)
          · exact False.elim (hx_ne_y1 rfl)
          · exact False.elim (hx_ne_y2 rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · obtain ⟨p', _⟩ := hC.1.exists_isPath ⟨.z j, hxC⟩ ⟨.a, haC⟩
            cases p' with
            | @cons _ u _ hadj _ =>
              have hu_ne : u ≠ ⟨.z j, hxC⟩ := ((gadget11.induce C).ne_of_adj hadj).symm
              have hadj' : gadget11.Adj u.1 (.z j) := hadj.symm
              have huC : u.1 ∈ ({.a, .y1, .y2, .z j} : Set Gadget11Vertex) := hC_eq ▸ u.2
              rcases huC with h | h | h | h
              · exact False.elim ((gadget11_not_adj_a_qz j).2 (h ▸ hadj'))
              · exact False.elim ((gadget11_not_adj_y1_qz j).2 (h ▸ hadj'))
              · exact False.elim (gadget11_not_adj_y2_z j (h ▸ hadj'))
              · exact False.elim (hu_ne (Subtype.ext h))
        obtain ⟨i, hi⟩ := gadget11_nonempty_index_of_clique123 hx_clique
        rcases hC.2 (.z i) with hmem | ⟨u, huC, hadj⟩
        · rw [hC_eq] at hmem
          rcases hmem with h | h | h | h
          · cases h
          · cases h
          · cases h
          · rw [← h] at hx_clique; simp [gadget11Clique] at hx_clique
        · rw [hC_eq] at huC
          rcases huC with rfl | rfl | rfl | rfl
          · exact (gadget11_not_adj_a_qz i).2 hadj
          · exact (gadget11_not_adj_y1_qz i).2 hadj
          · exact gadget11_not_adj_y2_z i hadj
          · exact gadget11_not_adj_z_of_mem hx_clique hi hadj
      · exact gadget11_cds_y1_not_y2 hC haC hy1C hy2C hle4
    · have hy2C : .y2 ∈ C := hy_mem.resolve_left hy1C
      let C' : Set Gadget11Vertex := gadget11Swap '' C
      have haC' : .a ∈ C' := ⟨.a, haC, rfl⟩
      have hy1C' : .y1 ∈ C' := ⟨.y2, hy2C, rfl⟩
      have hy2_not' : .y2 ∉ C' := by
        rintro ⟨u, huC, hu⟩
        have hu' : u = .y1 := gadget11Swap_injective (by simpa [gadget11Swap] using hu)
        exact hy1C (hu' ▸ huC)
      have hcard' : C'.ncard ≤ 4 := by
        simpa [C', Set.ncard_image_of_injective C gadget11Swap_injective] using hle4
      have hC'_conn : (gadget11.induce C').Connected := by
        let e : gadget11.induce C ≃g gadget11.induce C' :=
          { toFun := fun u => ⟨gadget11Swap u.1, Set.mem_image_of_mem gadget11Swap u.2⟩
            invFun := fun v => ⟨gadget11Swap v.1, by
              rcases v with ⟨vval, u, hu, hvu⟩
              dsimp at hvu ⊢
              rw [← hvu, gadget11Swap_involutive]
              exact hu⟩
            left_inv := fun u => Subtype.ext (gadget11Swap_involutive u.1)
            right_inv := fun v => Subtype.ext (gadget11Swap_involutive v.1)
            map_rel_iff' := fun {u v} => gadget11_swap_adj u.1 v.1 }
        exact e.connected_iff.mp hC.1
      have hC'_dom : ∀ w : Gadget11Vertex, w ∈ C' ∨ ∃ u ∈ C', gadget11.Adj u w := by
        intro w
        rcases hC.2 (gadget11Swap w) with hw | ⟨u, huC, hadj⟩
        · exact Or.inl ⟨gadget11Swap w, hw, gadget11Swap_involutive w⟩
        · refine Or.inr ⟨gadget11Swap u, Set.mem_image_of_mem gadget11Swap huC, ?_⟩
          rw [← gadget11Swap_involutive w, gadget11_swap_adj]
          exact hadj
      exact gadget11_cds_y1_not_y2 ⟨hC'_conn, hC'_dom⟩ haC' hy1C' hy2_not' hcard'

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
  let G := G₀.overFin hcard
  let e := G₀.overFinIso hcard
  have hG_conn : G.Connected := e.connected_iff.mp hG₀_conn
  have hG_min : G.minDegree = 11 := by
    have heq := e.minDegree_eq
    exact (by convert heq.symm.trans hG₀_min)
  have hG_cd : connectedDomNumber G = 8 * L - 2 := by
    rw [← connectedDomNumber_eq_of_iso e, hG₀_cd, lemma7_gadget]
  have hG_max : (maxLeaves G : ℝ) = (1 - (8 : ℝ) / (31 : ℝ)) * ((L * 31 : ℕ) : ℝ) + 2 := by
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by rw [Fintype.card_fin]; omega) hG_conn
    rw [Fintype.card_fin, hG_cd] at hmax
    have hle1 : 8 * L - 2 ≤ L * 31 := by omega
    have hle2 : 2 ≤ 8 * L := by omega
    rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    ring
  exact ⟨G, ⟨hG_conn, hG_min, hG_cd, hG_max⟩⟩

end LinialCounterexamples
