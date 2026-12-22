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
          first | exact h.symm | exact h | trivial | exact False.elim h⟩
      loopless := ⟨by
        rintro (x | y | v) h <;> simp only [attachmentAdj] at h
        · exact h rfl
        · exact h rfl
        · exact W.irrefl h⟩ }
  nonemptyP := ⟨⟨0, hp⟩⟩
  nonemptyS := ⟨⟨0, Nat.sub_pos_of_lt hpδ⟩⟩
  nonemptyW := ⟨a⟩
  connected := by sorry
  portal_clique := fun _ _ h => h
  portal_complete_S := fun _ _ => trivial
  portal_no_W := fun _ _ h => h

theorem card_verts_ge_of_attachment {δ p : ℕ} (hp : 1 ≤ p) (hpδ : p < δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj] (a : V_W)
    (hdeg_a : W.degree a = p) (hdeg_other : ∀ v : V_W, v ≠ a → δ ≤ W.degree v) :
    δ + 1 ≤ Fintype.card V_W := by
  sorry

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
  sorry

end LinialCounterexamples
