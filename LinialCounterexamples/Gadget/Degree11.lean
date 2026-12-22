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

open Classical in
theorem gadget11_card : Fintype.card Gadget11Vertex = 20 := by sorry

theorem gadget11_connected : gadget11.Connected := by sorry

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
  sorry

/-- Complementary adjacency for `v ∈ R ∪ A_1`: `v q_i ∈ E(W_11) ↔ i ∈ I(v) ↔ v z_i ∉ E(W_11)`. -/
theorem gadget11_complementary_adj {v : Gadget11Vertex}
    (hv : gadget11Clique v = 1 ∨ gadget11Clique v = 2) (i : Fin 4) :
    (gadget11.Adj v (.q i) ↔ i ∈ gadget11Index v) ∧
    (i ∈ gadget11Index v ↔ ¬ gadget11.Adj v (.z i)) := by
  sorry

/-- **Lemma 7** (`lem:gadget`). The degree-11 gadget satisfies `γ_c(W_11; a) = 5`. -/
theorem lemma7_gadget : rootedConnectedDomNumber gadget11 .a = 5 := by
  sorry

open Classical in
/-- Section 5.2 family for `δ = 11`: connected graphs on `31L` vertices of minimum degree `11`
with `γ_c = 8L - 2` and `L_max = (1 - 8/31) * (31L) + 2` for every `L ≥ 2`. -/
theorem degree11_minDegree {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * 31)),
      RealizesBlockParams 11 8 31 L G := by
  sorry

end LinialCounterexamples
