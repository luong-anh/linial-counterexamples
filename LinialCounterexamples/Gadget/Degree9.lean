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

theorem gadget9_card : Fintype.card Gadget9Vertex = 14 := by sorry
theorem gadget9_connected : gadget9.Connected := by sorry
theorem gadget9_deg_a : gadget9.degree .a = 3 := by sorry
theorem gadget9_deg_nonroot (x : Gadget9Vertex) (hx : x ≠ .a) : gadget9.degree x = 9 := by sorry

/-- **Lemma 6** (`lem:gadgetnine`). The degree-9 gadget satisfies `γ_c(W_9; a) = 4`. -/
theorem lemma6_gadgetnine : rootedConnectedDomNumber gadget9 .a = 4 := by
  sorry

open Classical in
/-- Section 5.1 family for `δ = 9`: `9`-regular connected graphs on `23L` vertices with
`γ_c = 7L - 2` and `L_max = (1 - 7/23) * (23L) + 2` for every even `L ≥ 2`. -/
theorem degree9_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 9 7 23 L G ∧ G.IsRegularOfDegree 9 := by
  sorry

end LinialCounterexamples
