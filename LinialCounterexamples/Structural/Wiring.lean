module

public import LinialCounterexamples.Structural.RootedDomination
public import LinialCounterexamples.Introduction
public import LinialCounterexamples.Basic.Combinatorics.SimpleGraph.Multigraph

/-! # Block wiring construction and Lemma 2

Formalizes the block wiring operation (`wiredGraph`) and **Lemma 2** (`lem:wiring`):
connectedness, simplicity, portal and non-portal degrees, `B'` connectedness, the exact
formula `γ_c(G_T) = (γ_c(B'; q) + 1) * L - 2`, and independence of `γ_c(B'; q)` from edges
induced inside `S`.
-/

@[expose] public section

namespace LinialCounterexamples

/-- A block graph `B` on vertex partition `P ⊔ S ⊔ W` satisfying the hypotheses of Lemma 2:
`P, S, W` are nonempty, `B` is connected, `P` induces a clique, `P` is complete to `S`, and `P`
has no edges to `W`. -/
structure WiringBlock (P S W : Type*) where
  /-- Underlying simple graph on `P ⊕ S ⊕ W`. -/
  graph : SimpleGraph (P ⊕ S ⊕ W)
  nonemptyP : Nonempty P
  nonemptyS : Nonempty S
  nonemptyW : Nonempty W
  connected : graph.Connected
  portal_clique : ∀ p₁ p₂ : P, p₁ ≠ p₂ → graph.Adj (.inl p₁) (.inl p₂)
  portal_complete_S : ∀ (p : P) (s : S), graph.Adj (.inl p) (.inr (.inl s))
  portal_no_W : ∀ (p : P) (w : W), ¬ graph.Adj (.inl p) (.inr (.inr w))

namespace WiringBlock

variable {P S W : Type*}

/-- Vertex subset of `B' = B - (P \ {q})`: the single portal `q` together with `S ⊔ W`. -/
def reducedVerts (P S W : Type*) (q : P) : Set (P ⊕ S ⊕ W) :=
  { v | match v with | .inl x => x = q | .inr _ => True }

/-- The reduced block `B' = B - (P \ {q})` as an induced subgraph. -/
def reducedGraph (B : WiringBlock P S W) (q : P) : SimpleGraph (reducedVerts P S W q) :=
  B.graph.induce (reducedVerts P S W q)

/-- The canonical root `q` inside `B'`. -/
def reducedRoot (P S W : Type*) (q : P) : reducedVerts P S W q :=
  ⟨.inl q, rfl⟩

/-- Two blocks agree outside `S` if all adjacencies except possibly those between two vertices of
`S` are identical. -/
def AgreeOutsideS (B₁ B₂ : WiringBlock P S W) : Prop :=
  (∀ p₁ p₂ : P, B₁.graph.Adj (.inl p₁) (.inl p₂) ↔ B₂.graph.Adj (.inl p₁) (.inl p₂)) ∧
  (∀ p : P, ∀ x : S ⊕ W, B₁.graph.Adj (.inl p) (.inr x) ↔ B₂.graph.Adj (.inl p) (.inr x)) ∧
  (∀ s : S, ∀ w : W,
    B₁.graph.Adj (.inr (.inl s)) (.inr (.inr w)) ↔ B₂.graph.Adj (.inr (.inl s)) (.inr (.inr w))) ∧
  (∀ w₁ w₂ : W,
    B₁.graph.Adj (.inr (.inr w₁)) (.inr (.inr w₂)) ↔
      B₂.graph.Adj (.inr (.inr w₁)) (.inr (.inr w₂)))

end WiringBlock

section WiredGraph

variable {P S W V_T : Type*}

/-- Given a block `B`, a loopless multigraph `T`, and for each vertex `i` of `T` a bijection
between edges incident with `i` and portals `P`, `wiredGraph B T assign` places copies of `B` on
`V_T × (P ⊕ S ⊕ W)` and joins the corresponding portal copies for each edge of `T`. -/
def wiredGraph (B : WiringBlock P S W) (T : SimpleGraph.LooplessMultigraph V_T)
    (assign : ∀ i : V_T, T.Incidence i ≃ P) :
    SimpleGraph (V_T × (P ⊕ S ⊕ W)) where
  Adj u v :=
    (u.1 = v.1 ∧ B.graph.Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ ∃ (p₁ p₂ : P), u.2 = .inl p₁ ∧ v.2 = .inl p₂ ∧
      ∃ (e : T.Edge) (h₁ : u.1 ∈ T.ends e) (h₂ : v.1 ∈ T.ends e),
        assign u.1 ⟨e, h₁⟩ = p₁ ∧ assign v.1 ⟨e, h₂⟩ = p₂)
  symm := ⟨by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ (⟨hi, hadj⟩ | ⟨hne, p₁, p₂, rfl, rfl, e, h₁, h₂, ha₁, ha₂⟩)
    · exact Or.inl ⟨hi.symm, hadj.symm⟩
    · exact Or.inr ⟨hne.symm, p₂, p₁, rfl, rfl, e, h₂, h₁, ha₂, ha₁⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (⟨_, hadj⟩ | ⟨hne, _⟩)
    · exact B.graph.irrefl hadj
    · exact hne rfl⟩

theorem exists_portalAssign {P V_T : Type*} [Fintype P] [Fintype V_T] [DecidableEq V_T]
    {T : SimpleGraph.LooplessMultigraph V_T} (hreg : T.IsRegularOfDegree (Fintype.card P)) :
    Nonempty (∀ i : V_T, T.Incidence i ≃ P) := by
  sorry

theorem wiredGraph_connected {P S W V_T : Type*} [Fintype P] [Fintype V_T] [DecidableEq V_T]
    (B : WiringBlock P S W) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (assign : ∀ i : V_T, T.Incidence i ≃ P) :
    (wiredGraph B T assign).Connected := by
  sorry

open Classical in
theorem wiredGraph_portal_degree {P S W V_T : Type*} [Fintype P] [Fintype S] [Fintype W]
    [Fintype V_T] [DecidableEq V_T] (B : WiringBlock P S W)
    {T : SimpleGraph.LooplessMultigraph V_T} (hreg : T.IsRegularOfDegree (Fintype.card P))
    (assign : ∀ i : V_T, T.Incidence i ≃ P) (i : V_T) (p : P) :
    (wiredGraph B T assign).degree (i, .inl p) = Fintype.card S + Fintype.card P := by
  sorry

open Classical in
theorem wiredGraph_nonportal_degree {P S W V_T : Type*} [Fintype P] [Fintype S] [Fintype W]
    [Fintype V_T] [DecidableEq V_T] (B : WiringBlock P S W)
    {T : SimpleGraph.LooplessMultigraph V_T} (assign : ∀ i : V_T, T.Incidence i ≃ P)
    (i : V_T) (v : S ⊕ W) :
    (wiredGraph B T assign).degree (i, .inr v) = B.graph.degree (.inr v) := by
  sorry

theorem reducedGraph_connected {P S W : Type*} (B : WiringBlock P S W) (q : P) :
    (B.reducedGraph q).Connected := by
  sorry

theorem reducedGraph_cds_iff {P S W : Type*} (B : WiringBlock P S W) (q : P) (A : Set (S ⊕ W)) :
    IsConnectedDominatingSet (B.reducedGraph q)
        (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A))) ↔
      (∀ w : W, Sum.inr w ∈ A ∨ ∃ x ∈ A, B.graph.Adj (.inr x) (.inr (.inr w))) ∧
      (∀ c : (B.graph.induce (Sum.inr '' A)).ConnectedComponent,
        ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A,
          (B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨_, hs⟩ = c) := by
  sorry

theorem rootedConnectedDomNumber_indep_of_S {P S W : Type*} [Finite P] [Finite S] [Finite W]
    (B₁ B₂ : WiringBlock P S W) (hagree : B₁.AgreeOutsideS B₂) (q : P) :
    rootedConnectedDomNumber (B₁.reducedGraph q) (WiringBlock.reducedRoot P S W q) =
      rootedConnectedDomNumber (B₂.reducedGraph q) (WiringBlock.reducedRoot P S W q) := by
  sorry

/-- **Lemma 2** (`lem:wiring`, Block wiring). For `L ≥ 2` and a connected `p`-regular loopless
multigraph `T` on `L` vertices, `γ_c(G_T) = (γ_c(B'; q) + 1) * L - 2`. Note the proof holds for
all `p ≥ 1` (in particular `p ∈ {2, 3}`). -/
theorem lemma2_wiring {P S W V_T : Type*} [Fintype P] [Fintype S] [Fintype W]
    [Fintype V_T] [DecidableEq V_T] (hL : 2 ≤ Fintype.card V_T)
    (B : WiringBlock P S W) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (hreg : T.IsRegularOfDegree (Fintype.card P))
    (assign : ∀ i : V_T, T.Incidence i ≃ P) (q : P) :
    connectedDomNumber (wiredGraph B T assign) =
      (rootedConnectedDomNumber (B.reducedGraph q) (WiringBlock.reducedRoot P S W q) + 1) *
        Fintype.card V_T - 2 := by
  sorry

/-- Reindex a wired graph over `Fin L` and `P ⊕ S ⊕ W` onto `Fin (L * m)` preserving all graph
invariants. -/
theorem wiredGraph_transfer_fin {P S W : Type*} [Fintype P] [Fintype S] [Fintype W]
    {L m : ℕ} (hm : Fintype.card P + Fintype.card S + Fintype.card W = m)
    (B : WiringBlock P S W) (T : SimpleGraph.LooplessMultigraph (Fin L))
    (assign : ∀ i : Fin L, T.Incidence i ≃ P) :
    ∃ G : SimpleGraph (Fin (L * m)),
      Nonempty (G ≃g wiredGraph B T assign) := by
  sorry

end WiredGraph

end LinialCounterexamples
