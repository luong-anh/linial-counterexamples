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
    Nonempty (∀ i : V_T, T.Incidence i ≃ P) :=
  ⟨fun i => Fintype.equivOfCardEq (hreg i)⟩

theorem wiredGraph_connected {P S W V_T : Type*} [Fintype P] [Fintype V_T] [DecidableEq V_T]
    (B : WiringBlock P S W) {T : SimpleGraph.LooplessMultigraph V_T}
    (hT : T.Connected) (assign : ∀ i : V_T, T.Incidence i ≃ P) :
    (wiredGraph B T assign).Connected := by
  obtain ⟨p₀⟩ := B.nonemptyP; obtain ⟨i₀⟩ := hT.nonempty
  have : Nonempty (V_T × (P ⊕ S ⊕ W)) := ⟨(i₀, .inl p₀)⟩
  let G := wiredGraph B T assign
  have hblock (i : V_T) (x y : P ⊕ S ⊕ W) : G.Reachable (i, x) (i, y) :=
    (B.connected x y).map ⟨(i, ·), fun h => Or.inl ⟨rfl, h⟩⟩
  have hT_reach {i j : V_T} (hr : T.toSimpleGraph.Reachable i j) :
      G.Reachable (i, .inl p₀) (j, .inl p₀) := by
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact .refl _
    | @cons a b _ hadj _ ih =>
      obtain ⟨hne, e, he⟩ := hadj
      have ha : a ∈ T.ends e := by rw [he]; simp
      have hb : b ∈ T.ends e := by rw [he]; simp
      have hadjG : G.Adj (a, .inl (assign a ⟨e, ha⟩)) (b, .inl (assign b ⟨e, hb⟩)) :=
        Or.inr ⟨hne, _, _, rfl, rfl, e, ha, hb, rfl, rfl⟩
      exact ((hblock a _ _).trans hadjG.reachable).trans ((hblock b _ _).trans ih)
  exact ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ =>
    ((hblock i₁ x₁ _).trans (hT_reach (hT.preconnected i₁ i₂))).trans (hblock i₂ _ x₂)⟩

private lemma sym2_eq_mk_of_ne {α : Type*} {a b : α} {z : Sym2 α}
    (hne : a ≠ b) (ha : a ∈ z) (hb : b ∈ z) : z = s(a, b) := by
  induction z using Sym2.ind with | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hne | rfl | exact Sym2.eq_swap

open Classical in
theorem wiredGraph_portal_degree {P S W V_T : Type*} [Fintype P] [Fintype S] [Fintype W]
    [Fintype V_T] [DecidableEq V_T] (B : WiringBlock P S W)
    {T : SimpleGraph.LooplessMultigraph V_T} (hreg : T.IsRegularOfDegree (Fintype.card P))
    (assign : ∀ i : V_T, T.Incidence i ≃ P) (i : V_T) (p : P) :
    (wiredGraph B T assign).degree (i, .inl p) = Fintype.card S + Fintype.card P := by
  let _ := hreg
  let G := wiredGraph B T assign
  let inc : T.Incidence i := (assign i).symm p
  let j₀ : V_T := T.otherEnd inc
  have hj₀_ne : j₀ ≠ i := T.otherEnd_ne inc
  have hj₀_mem : j₀ ∈ T.ends inc.1 := Sym2.other_mem inc.2
  let p₀ : P := assign j₀ ⟨inc.1, hj₀_mem⟩
  let N_P : Finset (V_T × (P ⊕ S ⊕ W)) := (Finset.univ.erase p).image fun p' => (i, .inl p')
  let N_S : Finset (V_T × (P ⊕ S ⊕ W)) := Finset.univ.image fun s : S => (i, .inr (.inl s))
  have hnf : G.neighborFinset (i, .inl p) = insert (j₀, .inl p₀) (N_P ∪ N_S) := by
    ext ⟨j, y⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_union,
      N_P, N_S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · intro hadjG
      rcases hadjG with ⟨hj, hadj⟩ | ⟨hne, p₁, p₂, hp₁, hy, e, h₁, h₂, ha₁, ha₂⟩
      · dsimp at hj; subst hj
        rcases y with p' | (s | w)
        · exact Or.inr (Or.inl ⟨p', fun h => B.graph.irrefl (h ▸ hadj), rfl⟩)
        · exact Or.inr (Or.inr ⟨s, rfl⟩)
        · exact (B.portal_no_W p w hadj).elim
      · dsimp at hne hp₁ hy h₁ h₂ ha₁ ha₂
        obtain rfl : p = p₁ := Sum.inl.inj hp₁
        have he : e = inc.1 :=
          congrArg (Subtype.val : T.Incidence i → T.Edge) ((assign i).injective (ha₁.trans ((assign i).apply_symm_apply p).symm))
        subst he
        have hj_eq : j = j₀ := by
          have : j ∈ s(i, j₀) := by
            dsimp [j₀, SimpleGraph.LooplessMultigraph.otherEnd]
            rw [Sym2.other_spec inc.2]; exact h₂
          exact (Sym2.mem_iff.mp this).resolve_left (Ne.symm hne)
        subst hj_eq
        exact Or.inl (Prod.ext rfl (hy.trans (congrArg Sum.inl ha₂.symm)))
    · rintro (heq | ⟨p', hne, heq⟩ | ⟨s, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨hj₀_ne.symm, p, p₀, rfl, rfl, inc.1, inc.2, hj₀_mem,
          (assign i).apply_symm_apply p, rfl⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, B.portal_clique p p' (Ne.symm hne)⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, B.portal_complete_S p s⟩
  have hnot_mem : (j₀, .inl p₀) ∉ N_P ∪ N_S := by
    simp only [Finset.mem_union, N_P, N_S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true]
    rintro (⟨_, _, heq⟩ | ⟨_, heq⟩)
    · exact hj₀_ne (Prod.mk.inj heq).1.symm
    · cases (Prod.mk.inj heq).2
  have hdisj : Disjoint N_P N_S := Finset.disjoint_left.mpr fun _ h1 h2 => by
    simp only [N_P, N_S, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true] at h1 h2
    obtain ⟨_, _, heq1⟩ := h1; obtain ⟨_, heq2⟩ := h2
    cases (Prod.mk.inj (heq1.trans heq2.symm)).2
  rw [← G.card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnot_mem,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)),
    Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd h))),
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Finset.card_univ]
  have hpos : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨p⟩
  omega

open Classical in
theorem wiredGraph_nonportal_degree {P S W V_T : Type*} [Fintype P] [Fintype S] [Fintype W]
    [Fintype V_T] [DecidableEq V_T] (B : WiringBlock P S W)
    {T : SimpleGraph.LooplessMultigraph V_T} (assign : ∀ i : V_T, T.Incidence i ≃ P)
    (i : V_T) (v : S ⊕ W) :
    (wiredGraph B T assign).degree (i, .inr v) = B.graph.degree (.inr v) := by
  let G := wiredGraph B T assign
  rw [← G.card_neighborFinset_eq_degree, ← B.graph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (u : V_T × (P ⊕ S ⊕ W)) _ => u.2) ?_ ?_ ?_
  · rintro ⟨j, y⟩ h
    rw [SimpleGraph.mem_neighborFinset] at h ⊢
    exact h.elim (fun h1 => h1.2) (fun h2 => by obtain ⟨_, _, _, hp, _⟩ := h2; cases hp)
  · rintro ⟨j₁, y₁⟩ h₁ ⟨j₂, y₂⟩ h₂ heq
    rw [SimpleGraph.mem_neighborFinset] at h₁ h₂
    have hj₁ : i = j₁ := h₁.elim (·.1) (fun h => by obtain ⟨_, _, _, hp, _⟩ := h; cases hp)
    have hj₂ : i = j₂ := h₂.elim (·.1) (fun h => by obtain ⟨_, _, _, hp, _⟩ := h; cases hp)
    exact Prod.ext (hj₁.symm.trans hj₂) heq
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact ⟨(i, y), (G.mem_neighborFinset _ _).mpr (Or.inl ⟨rfl, hy⟩), rfl⟩

private lemma reduced_reach_of_walk {P S W : Type*} (B : WiringBlock P S W) (q : P)
    {a b : P ⊕ S ⊕ W} (w : B.graph.Walk a b) (hb : b ∈ WiringBlock.reducedVerts P S W q) :
    (∀ ha : a ∈ WiringBlock.reducedVerts P S W q,
      (B.reducedGraph q).Reachable ⟨a, ha⟩ ⟨b, hb⟩) ∧
    (a ∉ WiringBlock.reducedVerts P S W q →
      (B.reducedGraph q).Reachable (WiringBlock.reducedRoot P S W q) ⟨b, hb⟩) := by
  induction w with
  | nil => exact ⟨fun _ => .refl _, fun hna => (hna hb).elim⟩
  | @cons a c _ hadj _ ih =>
    by_cases hc : c ∈ WiringBlock.reducedVerts P S W q
    · have hcb := (ih hb).1 hc
      refine ⟨fun ha => (show (B.reducedGraph q).Adj ⟨a, ha⟩ ⟨c, hc⟩ from hadj).reachable.trans hcb,
        fun hna => ?_⟩
      rcases a with p | _
      · rcases c with p' | (s | w₀)
        · have hp' : p' = q := hc; subst hp'; exact hcb
        · exact (show (B.reducedGraph q).Adj (WiringBlock.reducedRoot P S W q) ⟨.inr (.inl s), hc⟩
            from B.portal_complete_S q s).reachable.trans hcb
        · exact (B.portal_no_W p w₀ hadj).elim
      · exact (hna trivial).elim
    · have hqb := (ih hb).2 hc
      refine ⟨fun ha => ?_, fun _ => hqb⟩
      rcases c with p | _
      · rcases a with p' | (s | w₀)
        · have hp' : p' = q := ha; subst hp'; exact hqb
        · exact (show (B.reducedGraph q).Adj ⟨.inr (.inl s), ha⟩ (WiringBlock.reducedRoot P S W q)
            from (B.portal_complete_S q s).symm).reachable.trans hqb
        · exact (B.portal_no_W p w₀ hadj.symm).elim
      · exact (hc trivial).elim

theorem reducedGraph_connected {P S W : Type*} (B : WiringBlock P S W) (q : P) :
    (B.reducedGraph q).Connected := by
  have : Nonempty (WiringBlock.reducedVerts P S W q) := ⟨WiringBlock.reducedRoot P S W q⟩
  exact ⟨fun u v => (reduced_reach_of_walk B q (B.connected u.1 v.1).some v.2).1 u.2⟩

private lemma walk_induce_to_S {P S W : Type*} (B : WiringBlock P S W) (q : P) (A : Set (S ⊕ W))
    {u v : ↑(Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)) :
        Set (WiringBlock.reducedVerts P S W q))}
    (hu : u.1.1 ∈ Sum.inr '' A) (hv : v.1.1 = .inl q)
    (w : ((B.reducedGraph q).induce
      (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)))).Walk u v) :
    ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A,
      (B.graph.induce (Sum.inr '' A)).Reachable ⟨u.1.1, hu⟩ ⟨.inr (.inl s), hs⟩ := by
  cases w with
  | nil => obtain ⟨_, _, hx⟩ := hu; rw [hv] at hx; cases hx
  | @cons _ z _ hadj w' =>
    by_cases hz : z.1.1 = .inl q
    · rcases hu with ⟨s | w₀, hx, hxe⟩
      · have hs : (Sum.inr (.inl s) : P ⊕ S ⊕ W) ∈ Sum.inr '' A := ⟨.inl s, hx, rfl⟩
        exact ⟨s, hs, by rw [show (⟨u.1.1, ⟨.inl s, hx, hxe⟩⟩ : ↑(Sum.inr '' A : Set (P ⊕ S ⊕ W))) =
          ⟨.inr (.inl s), hs⟩ from Subtype.ext hxe.symm]⟩
      · exact (B.portal_no_W q w₀ (by rw [← hz, hxe]; exact hadj.symm)).elim
    · have hzA : z.1.1 ∈ Sum.inr '' A := z.2.resolve_left hz
      obtain ⟨s, hs, hr⟩ := walk_induce_to_S B q A hzA hv w'
      exact ⟨s, hs, (show (B.graph.induce (Sum.inr '' A)).Adj ⟨u.1.1, hu⟩ ⟨z.1.1, hzA⟩ from hadj).reachable.trans hr⟩

theorem reducedGraph_cds_iff {P S W : Type*} (B : WiringBlock P S W) (q : P) (A : Set (S ⊕ W)) :
    IsConnectedDominatingSet (B.reducedGraph q)
        (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A))) ↔
      (∀ w : W, Sum.inr w ∈ A ∨ ∃ x ∈ A, B.graph.Adj (.inr x) (.inr (.inr w))) ∧
      (∀ c : (B.graph.induce (Sum.inr '' A)).ConnectedComponent,
        ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A,
          (B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨_, hs⟩ = c) := by
  let D : Set (WiringBlock.reducedVerts P S W q) :=
    Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A))
  let q' := WiringBlock.reducedRoot P S W q
  have hq'_mem : q' ∈ D := Or.inl rfl
  constructor
  · rintro ⟨hconn, hdom⟩
    refine ⟨fun w => ?_, fun c => ?_⟩
    · rcases hdom ⟨.inr (.inr w), trivial⟩ with (hq | ⟨x, hx, hxeq⟩) | ⟨u, hu, hadj⟩
      · cases hq
      · cases Sum.inr.inj hxeq; exact Or.inl hx
      · rcases hu with hq | ⟨x, hx, hxeq⟩
        · exact (B.portal_no_W q w (by rw [← hq]; exact hadj)).elim
        · exact Or.inr ⟨x, hx, by change B.graph.Adj u.1 _ at hadj; rwa [← hxeq] at hadj⟩
    · obtain ⟨⟨y, hy⟩, hc⟩ := c.exists_rep
      have hy_red : y ∈ WiringBlock.reducedVerts P S W q := by obtain ⟨_, _, rfl⟩ := hy; trivial
      obtain ⟨s, hs, hr⟩ := walk_induce_to_S B q A hy rfl (hconn ⟨⟨y, hy_red⟩, Or.inr hy⟩ ⟨q', hq'_mem⟩).some
      exact ⟨s, hs, hc ▸ SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩
  · rintro ⟨hdomW, hcompS⟩
    refine ⟨?_, fun v => ?_⟩
    · have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
      let hom : B.graph.induce (Sum.inr '' A) →g (B.reducedGraph q).induce D :=
        ⟨fun ⟨y, hy⟩ => ⟨⟨y, by obtain ⟨_, _, rfl⟩ := hy; trivial⟩, Or.inr hy⟩, fun h => h⟩
      have hreach_q : ∀ u : D, ((B.reducedGraph q).induce D).Reachable ⟨q', hq'_mem⟩ u := fun u => by
        rcases u.2 with hq | hy
        · rw [show u = ⟨q', hq'_mem⟩ from Subtype.ext (Subtype.ext hq)]
        · obtain ⟨s, hs, hc⟩ :=
            hcompS ((B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨u.1.1, hy⟩)
          exact (show ((B.reducedGraph q).induce D).Adj ⟨q', hq'_mem⟩ (hom ⟨.inr (.inl s), hs⟩)
            from B.portal_complete_S q s).reachable.trans
            ((SimpleGraph.ConnectedComponent.eq.mp hc).map hom)
      exact ⟨fun u v => (hreach_q u).symm.trans (hreach_q v)⟩
    · rcases hv : v.1 with p | (s | w)
      · have hp : p = q := by simpa [WiringBlock.reducedVerts, hv] using v.2
        exact Or.inl (show v.1 ∈ insert (Sum.inl q : P ⊕ S ⊕ W) (Sum.inr '' A) from
          by rw [hv, hp]; exact Or.inl rfl)
      · exact Or.inr ⟨q', hq'_mem, by change B.graph.Adj (.inl q) v.1; rw [hv]; exact B.portal_complete_S q s⟩
      · rcases hdomW w with hwA | ⟨x, hxA, hadj⟩
        · exact Or.inl (show v.1 ∈ insert (Sum.inl q : P ⊕ S ⊕ W) (Sum.inr '' A) from
            by rw [hv]; exact Or.inr ⟨.inr w, hwA, rfl⟩)
        · exact Or.inr ⟨⟨.inr x, trivial⟩, Or.inr ⟨x, hxA, rfl⟩,
            by change B.graph.Adj (.inr x) v.1; rw [hv]; exact hadj⟩

private lemma agreeOutsideS_symm {P S W : Type*} {B₁ B₂ : WiringBlock P S W}
    (h : B₁.AgreeOutsideS B₂) : B₂.AgreeOutsideS B₁ :=
  ⟨fun p₁ p₂ => (h.1 p₁ p₂).symm, fun p x => (h.2.1 p x).symm,
   fun s w => (h.2.2.1 s w).symm, fun w₁ w₂ => (h.2.2.2 w₁ w₂).symm⟩

private lemma isConnectedDominatingSet_reduced_of_agree {P S W : Type*}
    (B₁ B₂ : WiringBlock P S W) (hagree : B₁.AgreeOutsideS B₂) (q : P)
    {D : Set (WiringBlock.reducedVerts P S W q)}
    (hq : WiringBlock.reducedRoot P S W q ∈ D)
    (hD : IsConnectedDominatingSet (B₁.reducedGraph q) D) :
    IsConnectedDominatingSet (B₂.reducedGraph q) D := by
  let q' := WiringBlock.reducedRoot P S W q
  refine ⟨?_, fun v => ?_⟩
  · have : Nonempty D := ⟨⟨q', hq⟩⟩
    have hwalk : ∀ {u v : D}, ((B₁.reducedGraph q).induce D).Walk u v → v = ⟨q', hq⟩ →
        ((B₂.reducedGraph q).induce D).Reachable u ⟨q', hq⟩ := by
      intro u v walk hv_eq
      induction walk with
      | nil => rw [hv_eq]
      | @cons a b _ hadj _ ih =>
        rcases ha : a.1.1 with p | (s | w₀)
        · have hp : p = q := by simpa [WiringBlock.reducedVerts, ha] using a.1.2
          rw [show a = ⟨q', hq⟩ from Subtype.ext (Subtype.ext (ha.trans (congrArg Sum.inl hp)))]
        · exact (show ((B₂.reducedGraph q).induce D).Adj a ⟨q', hq⟩ from by
            change B₂.graph.Adj a.1.1 (.inl q); rw [ha]; exact (B₂.portal_complete_S q s).symm).reachable
        · have hadj₂ : ((B₂.reducedGraph q).induce D).Adj a b := by
            change B₂.graph.Adj a.1.1 b.1.1; change B₁.graph.Adj a.1.1 b.1.1 at hadj
            rw [ha] at hadj ⊢
            rcases hb : b.1.1 with pb | (sb | wb)
            · exact (B₁.portal_no_W pb w₀ (hb ▸ hadj.symm)).elim
            · exact ((hagree.2.2.1 sb w₀).mp (hb ▸ hadj.symm)).symm
            · exact (hagree.2.2.2 w₀ wb).mp (hb ▸ hadj)
          exact hadj₂.reachable.trans (ih hv_eq)
    have hreach_q : ∀ u : D, ((B₂.reducedGraph q).induce D).Reachable u ⟨q', hq⟩ := fun u =>
      hwalk (hD.1 u ⟨q', hq⟩).some rfl
    exact ⟨fun u v => (hreach_q u).trans (hreach_q v).symm⟩
  · rcases hv : v.1 with p | (s | w)
    · have hp : p = q := by simpa [WiringBlock.reducedVerts, hv] using v.2
      exact Or.inl (by rwa [show v = q' from Subtype.ext (hv.trans (congrArg Sum.inl hp))])
    · exact Or.inr ⟨q', hq, by change B₂.graph.Adj (.inl q) v.1; rw [hv]; exact B₂.portal_complete_S q s⟩
    · rcases hD.2 v with hvD | ⟨u, huD, hadj⟩
      · exact Or.inl hvD
      · refine Or.inr ⟨u, huD, ?_⟩
        change B₂.graph.Adj u.1 v.1; change B₁.graph.Adj u.1 v.1 at hadj
        rw [hv] at hadj ⊢
        rcases hu : u.1 with pu | (su | wu)
        · exact (B₁.portal_no_W pu w (hu ▸ hadj)).elim
        · exact (hagree.2.2.1 su w).mp (hu ▸ hadj)
        · exact (hagree.2.2.2 wu w).mp (hu ▸ hadj)

theorem rootedConnectedDomNumber_indep_of_S {P S W : Type*} [Finite P] [Finite S] [Finite W]
    (B₁ B₂ : WiringBlock P S W) (hagree : B₁.AgreeOutsideS B₂) (q : P) :
    rootedConnectedDomNumber (B₁.reducedGraph q) (WiringBlock.reducedRoot P S W q) =
      rootedConnectedDomNumber (B₂.reducedGraph q) (WiringBlock.reducedRoot P S W q) :=
  congrArg sInf <| Set.ext fun _ =>
    ⟨fun ⟨D, hD, hq, h⟩ => ⟨D, isConnectedDominatingSet_reduced_of_agree B₁ B₂ hagree q hq hD, hq, h⟩,
     fun ⟨D, hD, hq, h⟩ => ⟨D, isConnectedDominatingSet_reduced_of_agree B₂ B₁ (agreeOutsideS_symm hagree) q hq hD, hq, h⟩⟩

open Classical in
private lemma card_portal_set {P S W V_T : Type*} [Fintype P] [Fintype V_T] [DecidableEq V_T]
    {T : SimpleGraph.LooplessMultigraph V_T} (assign : ∀ i : V_T, T.Incidence i ≃ P)
    (E : Finset T.Edge) :
    ({ v : V_T × (P ⊕ S ⊕ W) |
        ∃ e ∈ E, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) } :
      Set (V_T × (P ⊕ S ⊕ W))).ncard = 2 * E.card := by
  let f : (Σ e : E, { i : V_T // i ∈ T.ends e.1 }) → V_T × (P ⊕ S ⊕ W) :=
    fun ⟨e, i⟩ => (i.1, .inl (assign i.1 ⟨e.1, i.2⟩))
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, ⟨i₁, hi₁⟩⟩ ⟨e₂, ⟨i₂, hi₂⟩⟩ heq
    have hi_eq : i₁ = i₂ := congrArg Prod.fst heq; subst hi_eq
    have he_eq : e₁ = e₂ := Subtype.ext (congrArg (Subtype.val : T.Incidence i₁ → T.Edge)
      ((assign i₁).injective (Sum.inl.inj (congrArg Prod.snd heq))))
    subst he_eq; rfl
  have hrange : Set.range f =
      { v : V_T × (P ⊕ S ⊕ W) |
        ∃ e ∈ E, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) } := by
    ext ⟨i, x⟩; constructor
    · rintro ⟨⟨⟨e, he⟩, ⟨i', hi'⟩⟩, heq⟩
      have hi_eq : i' = i := congrArg Prod.fst heq; subst hi_eq
      exact ⟨e, he, hi', (congrArg Prod.snd heq).symm⟩
    · rintro ⟨e, he, hi, hx⟩; exact ⟨⟨⟨e, he⟩, ⟨i, hi⟩⟩, Prod.ext rfl hx.symm⟩
  have h_end_card (e : T.Edge) : Fintype.card { i : V_T // i ∈ T.ends e } = 2 := by
    have heq : Fintype.card { i : V_T // i ∈ T.ends e } = (T.ends e).toFinset.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        ⟨fun ⟨i, hi⟩ => ⟨i, Sym2.mem_toFinset.mpr hi⟩,
         fun ⟨i, hi⟩ => ⟨i, Sym2.mem_toFinset.mp hi⟩, fun _ => rfl, fun _ => rfl⟩
    rw [heq]; exact Sym2.card_toFinset_of_not_isDiag (T.ends e) (T.loopless e)
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f hf_inj).symm,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [h_end_card, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]

private lemma reduced_insert_ncard {P S W : Type*} [Finite P] [Finite S] [Finite W]
    (q : P) (A : Set (S ⊕ W)) :
    (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)) :
      Set (WiringBlock.reducedVerts P S W q)).ncard = 1 + A.ncard := by
  let q' := WiringBlock.reducedRoot P S W q
  let fA : S ⊕ W → WiringBlock.reducedVerts P S W q := fun x => ⟨.inr x, trivial⟩
  have hD_union :
      (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)) :
        Set (WiringBlock.reducedVerts P S W q)) = insert q' (fA '' A) := by
    ext ⟨v, hv⟩; rcases v with p | x
    · have hv_eq : (⟨.inl p, hv⟩ : WiringBlock.reducedVerts P S W q) = q' :=
        Subtype.ext (congrArg Sum.inl hv)
      rw [hv_eq]; exact ⟨fun _ => Set.mem_insert q' _, fun _ => Or.inl rfl⟩
    · constructor
      · rintro (h | ⟨y, hy, hyx⟩)
        · cases h
        · cases Sum.inr.inj hyx; exact Or.inr ⟨_, hy, rfl⟩
      · rintro (h | ⟨y, hy, hyx⟩)
        · cases congrArg Subtype.val h
        · exact Or.inr ⟨y, hy, congrArg Subtype.val hyx⟩
  have hq'_not : q' ∉ fA '' A := by rintro ⟨_, _, hx⟩; cases congrArg Subtype.val hx
  rw [hD_union, Set.ncard_insert_of_notMem hq'_not,
    Set.ncard_image_of_injective A (fun _ _ h => Sum.inr.inj (congrArg Subtype.val h)), Nat.add_comm]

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
  classical
  let _ := hreg
  let G := wiredGraph B T assign
  let B' := B.reducedGraph q
  let q' := WiringBlock.reducedRoot P S W q
  have hB'_conn : B'.Connected := reducedGraph_connected B q
  have hG_conn : G.Connected := wiredGraph_connected B hT assign
  have h1_le_rcd : 1 ≤ rootedConnectedDomNumber B' q' :=
    one_le_rootedConnectedDomNumber hB'_conn q'
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD_cds, hq'_mem, hD_card⟩ := exists_min_rooted_cds hB'_conn q'
    let A : Set (S ⊕ W) := { x : S ⊕ W | ⟨.inr x, trivial⟩ ∈ D }
    have hD_eq : D = Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)) := by
      ext ⟨v, hv⟩; rcases v with p | x
      · rw [show (⟨.inl p, hv⟩ : WiringBlock.reducedVerts P S W q) = q' from
          Subtype.ext (congrArg Sum.inl hv)]
        exact ⟨fun _ => Or.inl rfl, fun _ => hq'_mem⟩
      · simp [A]
    have hA_props := (reducedGraph_cds_iff B q A).mp (hD_eq ▸ hD_cds)
    have hD_ncard : D.ncard = 1 + A.ncard := by rw [hD_eq, reduced_insert_ncard q A]
    obtain ⟨ST, hST_le, hST_tree⟩ := hT.exists_isTree_le
    have hfE_ex (e_sym : ↑ST.edgeFinset) : ∃ e : T.Edge, T.ends e = e_sym.1 := by
      rcases e_sym with ⟨e_val, he_mem⟩
      have he : e_val ∈ ST.edgeSet := ST.mem_edgeFinset.mp he_mem
      induction e_val using Sym2.ind with | _ a b => exact (hST_le he).2
    choose fE hfE_ends using hfE_ex
    let E_T : Finset T.Edge := Finset.univ.image fE
    have hET_card : E_T.card = Fintype.card V_T - 1 := by
      have hinj : Function.Injective fE := fun e₁ e₂ h =>
        Subtype.ext (by rw [← hfE_ends e₁, ← hfE_ends e₂, h])
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
      have := hST_tree.card_edgeFinset; omega
    let P_C : Set (V_T × (P ⊕ S ⊕ W)) :=
      { v | ∃ e ∈ E_T, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) }
    let R_C : Set (V_T × (P ⊕ S ⊕ W)) := Set.univ ×ˢ (Sum.inr '' A)
    have hP_nonempty_block (i : V_T) : ∃ p : P, (i, .inl p) ∈ P_C := by
      obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V_T) i
      obtain ⟨w⟩ := hST_tree.connected i j
      cases w with
      | nil => exact (hji rfl).elim
      | @cons _ k _ hadj _ =>
        let e_sym : ↑ST.edgeFinset := ⟨s(i, k), ST.mem_edgeFinset.mpr hadj⟩
        have hi : i ∈ T.ends (fE e_sym) := by rw [hfE_ends e_sym]; exact Sym2.mem_mk_left i k
        exact ⟨assign i ⟨fE e_sym, hi⟩, fE e_sym, Finset.mem_image_of_mem fE (Finset.mem_univ _), hi, rfl⟩
    have hC_cds : IsConnectedDominatingSet G (P_C ∪ R_C) := by
      refine ⟨?_, fun ⟨i, x⟩ => ?_⟩
      · obtain ⟨i₀⟩ := hT.nonempty; obtain ⟨p₀, hp₀⟩ := hP_nonempty_block i₀
        have : Nonempty (P_C ∪ R_C : Set _) := ⟨⟨(i₀, .inl p₀), Or.inl hp₀⟩⟩
        have hportal_same (a : V_T) {pa pb : P} (ha : (a, .inl pa) ∈ P_C) (hb : (a, .inl pb) ∈ P_C) :
            (G.induce (P_C ∪ R_C)).Reachable ⟨(a, .inl pa), Or.inl ha⟩ ⟨(a, .inl pb), Or.inl hb⟩ :=
          if h : pa = pb then by subst h; exact .refl _
          else SimpleGraph.Adj.reachable (Or.inl ⟨rfl, B.portal_clique pa pb h⟩)
        have hreach_portals (i j : V_T) (pi pj : P)
            (hpi : (i, .inl pi) ∈ P_C) (hpj : (j, .inl pj) ∈ P_C) :
            (G.induce (P_C ∪ R_C)).Reachable ⟨(i, .inl pi), Or.inl hpi⟩ ⟨(j, .inl pj), Or.inl hpj⟩ := by
          obtain ⟨w⟩ := hST_tree.connected i j
          have hwalk : ∀ {u v : V_T} (_ : ST.Walk u v) (pa pb : P)
              (hpa : (u, .inl pa) ∈ P_C) (hpb : (v, .inl pb) ∈ P_C),
              (G.induce (P_C ∪ R_C)).Reachable ⟨(u, .inl pa), Or.inl hpa⟩ ⟨(v, .inl pb), Or.inl hpb⟩ := by
            intro u v w'; induction w' with
            | nil => intro pa pb hpa hpb; exact hportal_same _ hpa hpb
            | @cons a b _ hadj _ ih =>
              intro pa pb hpa hpb
              let e_sym : ↑ST.edgeFinset := ⟨s(a, b), ST.mem_edgeFinset.mpr hadj⟩
              have he_ET : fE e_sym ∈ E_T := Finset.mem_image_of_mem fE (Finset.mem_univ _)
              have ha : a ∈ T.ends (fE e_sym) := by rw [hfE_ends e_sym]; exact Sym2.mem_mk_left a b
              have hb : b ∈ T.ends (fE e_sym) := by rw [hfE_ends e_sym]; exact Sym2.mem_mk_right a b
              have hqa : (a, .inl (assign a ⟨fE e_sym, ha⟩)) ∈ P_C := ⟨fE e_sym, he_ET, ha, rfl⟩
              have hqb : (b, .inl (assign b ⟨fE e_sym, hb⟩)) ∈ P_C := ⟨fE e_sym, he_ET, hb, rfl⟩
              have h2 : (G.induce (P_C ∪ R_C)).Adj ⟨_, Or.inl hqa⟩ ⟨_, Or.inl hqb⟩ :=
                Or.inr ⟨ST.ne_of_adj hadj, _, _, rfl, rfl, fE e_sym, ha, hb, rfl, rfl⟩
              exact ((hportal_same a hpa hqa).trans h2.reachable).trans (ih _ pb hqb hpb)
          exact hwalk w pi pj hpi hpj
        have hreach_base : ∀ u : (P_C ∪ R_C : Set _),
            (G.induce (P_C ∪ R_C)).Reachable ⟨(i₀, .inl p₀), Or.inl hp₀⟩ u := by
          rintro ⟨⟨i, x⟩, ⟨e, he, hi, hxe⟩ | ⟨_, hxA⟩⟩
          · rw [show (⟨(i, x), Or.inl ⟨e, he, hi, hxe⟩⟩ : (P_C ∪ R_C : Set _)) =
              ⟨(i, .inl (assign i ⟨e, hi⟩)), Or.inl ⟨e, he, hi, rfl⟩⟩ from Subtype.ext (Prod.ext rfl hxe)]
            exact hreach_portals i₀ i p₀ _ hp₀ ⟨e, he, hi, rfl⟩
          · obtain ⟨pi, hpi⟩ := hP_nonempty_block i
            obtain ⟨s, hs, hcomp⟩ :=
              hA_props.2 ((B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨x, hxA⟩)
            let homA : B.graph.induce (Sum.inr '' A) →g G.induce (P_C ∪ R_C) :=
              ⟨fun ⟨y, hy⟩ => ⟨(i, y), Or.inr ⟨Set.mem_univ i, hy⟩⟩, fun h => Or.inl ⟨rfl, h⟩⟩
            have hadj_ps : (G.induce (P_C ∪ R_C)).Adj ⟨(i, .inl pi), Or.inl hpi⟩
                (homA ⟨.inr (.inl s), hs⟩) := Or.inl ⟨rfl, B.portal_complete_S pi s⟩
            exact (hreach_portals i₀ i p₀ pi hp₀ hpi).trans
              (hadj_ps.reachable.trans ((SimpleGraph.ConnectedComponent.eq.mp hcomp).map homA))
        exact ⟨fun u v => (hreach_base u).symm.trans (hreach_base v)⟩
      · rcases x with p | (s | w)
        · obtain ⟨pi, hpi⟩ := hP_nonempty_block i
          exact if h : p = pi then Or.inl (Or.inl (h ▸ hpi))
            else Or.inr ⟨(i, .inl pi), Or.inl hpi, Or.inl ⟨rfl, B.portal_clique pi p (Ne.symm h)⟩⟩
        · obtain ⟨pi, hpi⟩ := hP_nonempty_block i
          exact Or.inr ⟨(i, .inl pi), Or.inl hpi, Or.inl ⟨rfl, B.portal_complete_S pi s⟩⟩
        · exact (hA_props.1 w).elim
            (fun hw => Or.inl (Or.inr ⟨Set.mem_univ i, .inr w, hw, rfl⟩))
            (fun ⟨y, hy, hadj⟩ => Or.inr ⟨(i, .inr y), Or.inr ⟨Set.mem_univ i, y, hy, rfl⟩,
              Or.inl ⟨rfl, hadj⟩⟩)
    have hdisj : Disjoint P_C R_C := Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩ => by
      rw [h1] at h2; cases h2
    have hC_card : (P_C ∪ R_C).ncard =
        (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T - 2 := by
      rw [Set.ncard_union_eq hdisj, card_portal_set assign E_T, hET_card,
        Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
        Set.ncard_image_of_injective A Sum.inr_injective]
      have hA_card : (1 : ℤ) + (A.ncard : ℤ) = (rootedConnectedDomNumber B' q' : ℤ) := by
        exact_mod_cast (hD_ncard.symm.trans hD_card)
      zify [h1_le_rcd, (by omega : 1 ≤ Fintype.card V_T),
        (by nlinarith : 2 ≤ (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T)]
      rw [← hA_card]; ring
    exact hC_card ▸ connectedDomNumber_le_ncard hC_cds
  · obtain ⟨C, hC_cds, hC_card⟩ := exists_min_connectedDominatingSet hG_conn
    rw [← hC_card]
    let C_P : Set (V_T × (P ⊕ S ⊕ W)) := { v ∈ C | ∃ p : P, v.2 = .inl p }
    let C_R : Set (V_T × (P ⊕ S ⊕ W)) := { v ∈ C | ∃ x : S ⊕ W, v.2 = .inr x }
    have hC_eq : C = C_P ∪ C_R := by ext ⟨_, p | (s | w)⟩ <;> simp [C_P, C_R]
    have hdisj : Disjoint C_P C_R := Set.disjoint_left.mpr fun ⟨_, _⟩ ⟨_, _, hp⟩ ⟨_, _, hy⟩ => by
      rw [hp] at hy; cases hy
    let A : V_T → Set (S ⊕ W) := fun i => { x : S ⊕ W | (i, .inr x) ∈ C }
    have hA_domW (i : V_T) (w : W) :
        Sum.inr w ∈ A i ∨ ∃ x ∈ A i, B.graph.Adj (.inr x) (.inr (.inr w)) := by
      rcases hC_cds.2 (i, .inr (.inr w)) with hw | ⟨⟨j, y⟩, hyC, hadj⟩
      · exact Or.inl hw
      · rcases hadj with ⟨hji, hadjB⟩ | ⟨_, _, _, _, hy_eq, _⟩
        · obtain rfl : j = i := hji
          rcases y with p | x
          · exact (B.portal_no_W p w hadjB).elim
          · exact Or.inr ⟨x, hyC, hadjB⟩
        · cases hy_eq
    have hA_nonempty (i : V_T) : (A i).Nonempty := by
      obtain ⟨w₀⟩ := B.nonemptyW
      exact (hA_domW i w₀).elim (fun hw => ⟨.inr w₀, hw⟩) (fun ⟨x, hx, _⟩ => ⟨x, hx⟩)
    have hCR_card : C_R.ncard = ∑ i : V_T, (A i).ncard := by
      let eqv : C_R ≃ Σ i : V_T, A i :=
        { toFun := fun ⟨⟨i, y⟩, hyC, hyR⟩ => match y, hyC, hyR with
            | .inl _, _, h => False.elim (by rcases h with ⟨_, h'⟩; cases h')
            | .inr x, hyC, _ => ⟨i, ⟨x, hyC⟩⟩
          invFun := fun ⟨i, ⟨x, hx⟩⟩ => ⟨(i, .inr x), hx, x, rfl⟩
          left_inv := by rintro ⟨⟨_, _ | _⟩, _, _, h⟩; cases h; rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_coe_set_eq, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun i _ => by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hA_rcd (i : V_T) : rootedConnectedDomNumber B' q' ≤ 1 + (A i).ncard := by
      have hcomp (c : (B.graph.induce (Sum.inr '' A i)).ConnectedComponent) :
          ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A i,
            (B.graph.induce (Sum.inr '' A i)).connectedComponentMk ⟨_, hs⟩ = c := by
        obtain ⟨⟨_, x₀, hx₀A, rfl⟩, hc⟩ := c.exists_rep
        obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V_T) i
        obtain ⟨y₁, hy₁A⟩ := hA_nonempty j
        have hexit : ∀ {u v : C} (hu_i : u.1.1 = i) (hu_r : ∃ x, u.1.2 = .inr x)
            (hv_ne : v.1.1 ≠ i) (_ : (G.induce C).Walk u v),
            ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A i,
              (B.graph.induce (Sum.inr '' A i)).Reachable
                ⟨u.1.2, by obtain ⟨x, hx⟩ := hu_r; exact ⟨x, by simp [A, ← hu_i, ← hx, u.2], hx.symm⟩⟩
                ⟨.inr (.inl s), hs⟩ := by
          intro u v hu_i hu_r hv_ne w; induction w with
          | nil => exact (hv_ne hu_i).elim
          | @cons a b _ hadj _ ih =>
            change G.Adj a.1 b.1 at hadj
            obtain ⟨x, hx⟩ := hu_r
            have ⟨hab_i, hadjB⟩ : a.1.1 = b.1.1 ∧ B.graph.Adj a.1.2 b.1.2 :=
              hadj.elim id (fun h => by obtain ⟨_, _, _, ha_eq, _⟩ := h; rw [hx] at ha_eq; cases ha_eq)
            by_cases hb_r : ∃ x', b.1.2 = .inr x'
            · obtain ⟨x', hb_x⟩ := hb_r
              obtain ⟨s, hs, hr⟩ := ih (hab_i.symm.trans hu_i) ⟨x', hb_x⟩ hv_ne
              exact ⟨s, hs, (show (B.graph.induce (Sum.inr '' A i)).Adj
                ⟨a.1.2, ⟨x, by simp [A, ← hu_i, ← hx, a.2], hx.symm⟩⟩
                ⟨b.1.2, ⟨x', by change (i, .inr x') ∈ C; rw [← hu_i, hab_i, ← hb_x]; exact b.2, hb_x.symm⟩⟩
                from hadjB).reachable.trans hr⟩
            · rcases hb_y : b.1.2 with p | x'
              · rcases x with s | w₀
                · have ha_mem : (.inl s : S ⊕ W) ∈ A i := by
                    change (i, .inr (.inl s)) ∈ C; rw [← hu_i, ← hx]; exact a.2
                  have hs : (Sum.inr (.inl s) : P ⊕ S ⊕ W) ∈ Sum.inr '' A i := ⟨.inl s, ha_mem, rfl⟩
                  exact ⟨s, hs, by rw [show (⟨a.1.2, ⟨.inl s, ha_mem, hx.symm⟩⟩ : ↑(Sum.inr '' A i)) =
                    ⟨.inr (.inl s), hs⟩ from Subtype.ext hx]⟩
                · exact (B.portal_no_W p w₀ (by rw [hx, hb_y] at hadjB; exact hadjB.symm)).elim
              · exact (hb_r ⟨x', hb_y⟩).elim
        obtain ⟨s, hs, hr⟩ := hexit rfl ⟨x₀, rfl⟩ hji (hC_cds.1 ⟨(i, .inr x₀), hx₀A⟩ ⟨(j, .inr y₁), hy₁A⟩).some
        exact ⟨s, hs, hc ▸ SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩
      have hDi_cds : IsConnectedDominatingSet B' (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A i))) :=
        (reducedGraph_cds_iff B q (A i)).mpr ⟨hA_domW i, hcomp⟩
      exact (rootedConnectedDomNumber_le_ncard hDi_cds (Or.inl rfl)).trans_eq (reduced_insert_ncard q (A i))
    let H_C : SimpleGraph V_T :=
      { Adj := fun i j => i ≠ j ∧
          ∃ (e : T.Edge) (hi : i ∈ T.ends e) (hj : j ∈ T.ends e),
            T.ends e = s(i, j) ∧
            (i, .inl (assign i ⟨e, hi⟩)) ∈ C ∧ (j, .inl (assign j ⟨e, hj⟩)) ∈ C
        symm := ⟨by
          rintro i j ⟨hne, e, hi, hj, hends, hci, hcj⟩
          exact ⟨hne.symm, e, hj, hi, hends.trans Sym2.eq_swap, hcj, hci⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    have hHC_conn : H_C.Connected := by
      have : Nonempty V_T := hT.nonempty
      have hreach : ∀ {u v : C} (_ : (G.induce C).Walk u v), H_C.Reachable u.1.1 v.1.1 := by
        intro u v w; induction w with
        | nil => exact .refl _
        | @cons a b _ hadj _ ih =>
          by_cases hab : a.1.1 = b.1.1
          · rwa [hab]
          · rcases hadj with ⟨hab', _⟩ | ⟨hne, _, _, hp₁, hp₂, e, ha, hb, ha₁, ha₂⟩
            · exact (hab hab').elim
            · dsimp at hne hp₁ hp₂ ha hb ha₁ ha₂
              have hca : (a.1.1, Sum.inl (assign a.1.1 ⟨e, ha⟩)) ∈ C := by
                have := a.2; rwa [show (a.1.1, Sum.inl (assign a.1.1 ⟨e, ha⟩)) = a.1 from
                  Prod.ext rfl ((congrArg Sum.inl ha₁).trans hp₁.symm)]
              have hcb : (b.1.1, Sum.inl (assign b.1.1 ⟨e, hb⟩)) ∈ C := by
                have := b.2; rwa [show (b.1.1, Sum.inl (assign b.1.1 ⟨e, hb⟩)) = b.1 from
                  Prod.ext rfl ((congrArg Sum.inl ha₂).trans hp₂.symm)]
              exact (show H_C.Adj a.1.1 b.1.1 from
                ⟨hne, e, ha, hb, sym2_eq_mk_of_ne hne ha hb, hca, hcb⟩).reachable.trans ih
      exact ⟨fun i j => by
        obtain ⟨xi, hxi⟩ := hA_nonempty i; obtain ⟨xj, hxj⟩ := hA_nonempty j
        exact hreach (hC_cds.1 ⟨(i, .inr xi), hxi⟩ ⟨(j, .inr xj), hxj⟩).some⟩
    have hHC_edge (e_sym : ↑H_C.edgeFinset) :
        ∃ e : T.Edge, T.ends e = e_sym.1 ∧
          ∀ (i : V_T) (hi : i ∈ T.ends e), (i, .inl (assign i ⟨e, hi⟩)) ∈ C := by
      rcases e_sym with ⟨e_val, he_mem⟩
      have he' : e_val ∈ H_C.edgeSet := H_C.mem_edgeFinset.mp he_mem
      induction e_val using Sym2.ind with | _ a b =>
        obtain ⟨_, e, _, _, hends, hca, hcb⟩ := he'
        exact ⟨e, hends, fun i hi => by
          rcases Sym2.mem_iff.mp (hends ▸ hi) with rfl | rfl <;> assumption⟩
    choose gE hgE_ends hgE_mem using hHC_edge
    let E_C : Finset T.Edge := Finset.univ.image gE
    have hEC_card : Fintype.card V_T - 1 ≤ E_C.card := by
      have hinj : Function.Injective gE := fun e₁ e₂ h =>
        Subtype.ext (by rw [← hgE_ends e₁, ← hgE_ends e₂, h])
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
      have hvert := hHC_conn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hvert
      omega
    have hP_sub_le :
        ({ v : V_T × (P ⊕ S ⊕ W) |
            ∃ e ∈ E_C, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) } : Set _) ⊆ C_P := by
      rintro ⟨i, x⟩ ⟨e, heEC, hi, hx⟩
      dsimp at hi hx
      obtain ⟨e_sym, _, rfl⟩ := Finset.mem_image.mp heEC
      exact ⟨by rw [hx]; exact hgE_mem e_sym i hi, assign i ⟨gE e_sym, hi⟩, hx⟩
    have hCP_ge : 2 * Fintype.card V_T - 2 ≤ C_P.ncard := by
      have := (card_portal_set (S := S) (W := W) assign E_C).symm.trans_le
        (Set.ncard_le_ncard hP_sub_le (Set.toFinite C_P)); omega
    have hCR_ge : (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T ≤ C_R.ncard := by
      rw [hCR_card]
      calc (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T
        _ = ∑ _i : V_T, (rootedConnectedDomNumber B' q' - 1) := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ i : V_T, (A i).ncard := Finset.sum_le_sum fun i _ => by have := hA_rcd i; omega
    rw [hC_eq, Set.ncard_union_eq hdisj]
    have hid : (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T - 2 =
        (2 * Fintype.card V_T - 2) + (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T := by
      zify [h1_le_rcd, (by omega : 2 ≤ 2 * Fintype.card V_T),
        (by nlinarith : 2 ≤ (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T)]; ring
    exact hid ▸ Nat.add_le_add hCP_ge hCR_ge

/-- Reindex a wired graph over `Fin L` and `P ⊕ S ⊕ W` onto `Fin (L * m)` preserving all graph
invariants. -/
theorem wiredGraph_transfer_fin {P S W : Type*} [Fintype P] [Fintype S] [Fintype W]
    {L m : ℕ} (hm : Fintype.card P + Fintype.card S + Fintype.card W = m)
    (B : WiringBlock P S W) (T : SimpleGraph.LooplessMultigraph (Fin L))
    (assign : ∀ i : Fin L, T.Incidence i ≃ P) :
    ∃ G : SimpleGraph (Fin (L * m)),
      Nonempty (G ≃g wiredGraph B T assign) := by
  let e_SW : S ⊕ W ≃ Fin (Fintype.card S + Fintype.card W) :=
    ((Fintype.equivFin S).sumCongr (Fintype.equivFin W)).trans finSumFinEquiv
  let e_PSW : P ⊕ S ⊕ W ≃ Fin m :=
    (((Fintype.equivFin P).sumCongr e_SW).trans finSumFinEquiv).trans
      (Fin.castOrderIso (by omega)).toEquiv
  let e : Fin L × (P ⊕ S ⊕ W) ≃ Fin (L * m) :=
    ((Equiv.refl (Fin L)).prodCongr e_PSW).trans finProdFinEquiv
  refine ⟨(wiredGraph B T assign).comap e.symm, ⟨SimpleGraph.Iso.comap e.symm _⟩⟩

end WiredGraph

end LinialCounterexamples
