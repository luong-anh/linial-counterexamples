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
  obtain ⟨p₀⟩ := B.nonemptyP
  obtain ⟨i₀⟩ := hT.nonempty
  have : Nonempty (V_T × (P ⊕ S ⊕ W)) := ⟨(i₀, .inl p₀)⟩
  let G := wiredGraph B T assign
  have hblock : ∀ (i : V_T) (x y : P ⊕ S ⊕ W), G.Reachable (i, x) (i, y) := by
    intro i x y
    let hom : B.graph →g G :=
      { toFun := fun z => (i, z)
        map_rel' := fun hadj => Or.inl ⟨rfl, hadj⟩ }
    exact (B.connected x y).map hom
  have hT_reach : ∀ i j : V_T, T.toSimpleGraph.Reachable i j →
      G.Reachable (i, .inl p₀) (j, .inl p₀) := by
    intro i j hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hadj _ ih =>
      obtain ⟨hne, e, he⟩ := hadj
      have ha : a ∈ T.ends e := by rw [he]; simp
      have hb : b ∈ T.ends e := by rw [he]; simp
      let pa := assign a ⟨e, ha⟩
      let pb := assign b ⟨e, hb⟩
      have hadjG : G.Adj (a, .inl pa) (b, .inl pb) :=
        Or.inr ⟨hne, pa, pb, rfl, rfl, e, ha, hb, rfl, rfl⟩
      exact ((hblock a (.inl p₀) (.inl pa)).trans hadjG.reachable).trans
        ((hblock b (.inl pb) (.inl p₀)).trans ih)
  refine ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ => ?_⟩
  exact ((hblock i₁ x₁ (.inl p₀)).trans (hT_reach i₁ i₂ (hT.preconnected i₁ i₂))).trans
    (hblock i₂ (.inl p₀) x₂)

private lemma sym2_eq_mk_of_ne {α : Type*} {a b : α} {z : Sym2 α}
    (hne : a ≠ b) (ha : a ∈ z) (hb : b ∈ z) : z = s(a, b) := by
  induction z using Sym2.ind with
  | _ x y =>
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne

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
  have hadj_inter : G.Adj (i, .inl p) (j₀, .inl p₀) :=
    Or.inr ⟨hj₀_ne.symm, p, p₀, rfl, rfl, inc.1, inc.2, hj₀_mem,
      (assign i).apply_symm_apply p, rfl⟩
  let toFun : P ⊕ S → G.neighborSet (i, .inl p)
    | .inl p' =>
      if h : p' = p then ⟨(j₀, .inl p₀), hadj_inter⟩
      else ⟨(i, .inl p'), Or.inl ⟨rfl, B.portal_clique p p' (Ne.symm h)⟩⟩
    | .inr s => ⟨(i, .inr (.inl s)), Or.inl ⟨rfl, B.portal_complete_S p s⟩⟩
  let invFun : G.neighborSet (i, .inl p) → P ⊕ S := fun ⟨⟨j, y⟩, hy⟩ =>
    if hj : j = i then
      match y with
      | .inl p' => .inl p'
      | .inr (.inl s) => .inr s
      | .inr (.inr w) => False.elim (by
          simp only [SimpleGraph.mem_neighborSet, G, wiredGraph] at hy
          rcases hy with ⟨_, hadj⟩ | ⟨hne, _⟩
          · exact B.portal_no_W p w hadj
          · exact hne hj.symm)
    else .inl p
  let eqv : P ⊕ S ≃ G.neighborSet (i, .inl p) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        rcases x with p' | s
        · by_cases h : p' = p
          · dsimp only [toFun, invFun]
            rw [dite_eq_left h, dite_eq_right hj₀_ne]
            exact congrArg Sum.inl h.symm
          · dsimp only [toFun, invFun]
            rw [dite_eq_right h, dite_eq_left rfl]
        · dsimp only [toFun, invFun]
          rw [dite_eq_left rfl]
      right_inv := fun ⟨⟨j, y⟩, hy⟩ => by
        simp only [SimpleGraph.mem_neighborSet, G, wiredGraph] at hy
        by_cases hj : j = i
        · subst hj
          rcases hy with ⟨_, hadj⟩ | ⟨hne, _⟩
          · rcases y with p' | (s | w)
            · have hne : p' ≠ p := fun heq => B.graph.loopless.irrefl (.inl p) (heq ▸ hadj)
              dsimp only [invFun, toFun]
              rw [dite_eq_left rfl]
              dsimp
              rw [dite_eq_right hne]
            · dsimp only [invFun, toFun]
              rw [dite_eq_left rfl]
            · exact False.elim (B.portal_no_W p w hadj)
          · exact False.elim (hne rfl)
        · rcases hy with ⟨hij, _⟩ | ⟨_, p₁, p₂, hp₁, hy_eq, e, h₁, h₂, ha₁, ha₂⟩
          · exact False.elim (hj hij.symm)
          · obtain rfl : p = p₁ := Sum.inl.inj hp₁
            have hinc : (⟨e, h₁⟩ : T.Incidence i) = inc :=
              (assign i).injective (by simp [inc, ha₁])
            have he : e = inc.1 := congrArg Subtype.val hinc
            subst he
            have hj_mem : j ∈ s(i, j₀) := by
              dsimp only [j₀, SimpleGraph.LooplessMultigraph.otherEnd]
              rw [Sym2.other_spec inc.2]
              exact h₂
            rw [Sym2.mem_iff] at hj_mem
            obtain rfl : j = j₀ := hj_mem.resolve_left hj
            have hp₂ : p₂ = p₀ := by rw [← ha₂]
            have hy_eq' : y = .inl p₀ := hy_eq.trans (congrArg Sum.inl hp₂)
            subst hy_eq'
            dsimp only [invFun, toFun]
            rw [dite_eq_right hj]
            dsimp
            rw [dite_eq_left rfl] }
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def, Set.toFinset_card,
    ← Fintype.card_congr eqv, Fintype.card_sum, Nat.add_comm]

open Classical in
theorem wiredGraph_nonportal_degree {P S W V_T : Type*} [Fintype P] [Fintype S] [Fintype W]
    [Fintype V_T] [DecidableEq V_T] (B : WiringBlock P S W)
    {T : SimpleGraph.LooplessMultigraph V_T} (assign : ∀ i : V_T, T.Incidence i ≃ P)
    (i : V_T) (v : S ⊕ W) :
    (wiredGraph B T assign).degree (i, .inr v) = B.graph.degree (.inr v) := by
  let eqv : (wiredGraph B T assign).neighborSet (i, .inr v) ≃ B.graph.neighborSet (.inr v) :=
    { toFun := fun ⟨⟨j, y⟩, hj⟩ => ⟨y, by
        simp only [SimpleGraph.mem_neighborSet, wiredGraph] at hj ⊢
        rcases hj with ⟨_, hadj⟩ | ⟨_, _, _, hp₁, _⟩
        · exact hadj
        · simp at hp₁⟩
      invFun := fun ⟨y, hy⟩ => ⟨(i, y), Or.inl ⟨rfl, hy⟩⟩
      left_inv := fun ⟨⟨j, y⟩, hj⟩ => by
        rcases hj with ⟨hj_eq, _⟩ | ⟨_, _, _, hp₁, _⟩
        · dsimp at hj_eq
          obtain rfl : i = j := hj_eq
          rfl
        · simp at hp₁
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset_def,
    SimpleGraph.neighborFinset_def, Set.toFinset_card, Set.toFinset_card, Fintype.card_congr eqv]

private lemma reduced_walk_exit {P S W : Type*} (B : WiringBlock P S W) (q : P)
    {y : P ⊕ S ⊕ W} (hy : y ∉ WiringBlock.reducedVerts P S W q)
    {v : WiringBlock.reducedVerts P S W q} (w : B.graph.Walk y v.1) :
    ∃ (z : WiringBlock.reducedVerts P S W q) (w' : B.graph.Walk z.1 v.1),
      w'.length < w.length ∧ (z.1 = .inl q ∨ ∃ s : S, z.1 = .inr (.inl s)) := by
  cases w with
  | nil => exact False.elim (hy v.2)
  | @cons _ z _ hadj w' =>
    by_cases hz : z ∈ WiringBlock.reducedVerts P S W q
    · refine ⟨⟨z, hz⟩, w', Nat.lt_succ_self _, ?_⟩
      rcases y with p | (s | w₀)
      · rcases z with p' | (s' | w₁)
        · left
          exact congrArg Sum.inl hz
        · exact Or.inr ⟨s', rfl⟩
        · exact False.elim (B.portal_no_W p w₁ hadj)
      · exact False.elim (hy trivial)
      · exact False.elim (hy trivial)
    · obtain ⟨z', w'', hlen, hkind⟩ := reduced_walk_exit B q hz w'
      exact ⟨z', w'', Nat.lt_trans hlen (Nat.lt_succ_self _), hkind⟩

private lemma reduced_reach_of_walk_le {P S W : Type*} (B : WiringBlock P S W) (q : P) :
    ∀ (n : ℕ) {a b : P ⊕ S ⊕ W} (w : B.graph.Walk a b)
      (ha : a ∈ WiringBlock.reducedVerts P S W q)
      (hb : b ∈ WiringBlock.reducedVerts P S W q),
      w.length ≤ n → (B.reducedGraph q).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | 0, _, _, w, _, _, hlen => by
    cases w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hlen
  | n + 1, a, b, w, ha, hb, hlen => by
    cases w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons _ c _ hadj w' =>
      simp only [SimpleGraph.Walk.length_cons] at hlen
      by_cases hc : c ∈ WiringBlock.reducedVerts P S W q
      · have hadj' : (B.reducedGraph q).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
        exact hadj'.reachable.trans (reduced_reach_of_walk_le B q n w' hc hb (by omega))
      · have hc_inl : ∃ p, c = .inl p := by
          rcases c with p | x
          · exact ⟨p, rfl⟩
          · exact False.elim (hc trivial)
        obtain ⟨p, rfl⟩ := hc_inl
        have hu_reach : (B.reducedGraph q).Reachable ⟨a, ha⟩ (WiringBlock.reducedRoot P S W q) := by
          rcases a with p' | (s | w₀)
          · have hp' : p' = q := ha
            have ha_eq : (⟨.inl p', ha⟩ : WiringBlock.reducedVerts P S W q) =
                WiringBlock.reducedRoot P S W q := Subtype.ext (congrArg Sum.inl hp')
            rw [ha_eq]
          · have hadj_q : (B.reducedGraph q).Adj ⟨.inr (.inl s), ha⟩
                (WiringBlock.reducedRoot P S W q) := (B.portal_complete_S q s).symm
            exact hadj_q.reachable
          · exact False.elim (B.portal_no_W p w₀ hadj.symm)
        obtain ⟨z, w_tail, _, hz⟩ := reduced_walk_exit B q hc (v := ⟨b, hb⟩) w'
        have hz_reach : (B.reducedGraph q).Reachable (WiringBlock.reducedRoot P S W q) z := by
          rcases hz with hq | ⟨s, hs⟩
          · have : z = WiringBlock.reducedRoot P S W q := Subtype.ext hq
            rw [this]
          · have hadj_z : (B.reducedGraph q).Adj (WiringBlock.reducedRoot P S W q) z := by
              change B.graph.Adj (.inl q) z.1
              rw [hs]
              exact B.portal_complete_S q s
            exact hadj_z.reachable
        exact hu_reach.trans
          (hz_reach.trans (reduced_reach_of_walk_le B q n w_tail z.2 hb (by omega)))

theorem reducedGraph_connected {P S W : Type*} (B : WiringBlock P S W) (q : P) :
    (B.reducedGraph q).Connected := by
  have : Nonempty (WiringBlock.reducedVerts P S W q) := ⟨WiringBlock.reducedRoot P S W q⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := B.connected u.1 v.1
  exact reduced_reach_of_walk_le B q w.length w u.2 v.2 le_rfl

private lemma walk_induce_to_S {P S W : Type*} (B : WiringBlock P S W) (q : P) (A : Set (S ⊕ W))
    {u v : ↑(Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)) :
        Set (WiringBlock.reducedVerts P S W q))}
    (hu : u.1.1 ∈ Sum.inr '' A) (hv : v.1.1 = .inl q)
    (w : ((B.reducedGraph q).induce
      (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)))).Walk u v) :
    ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A,
      (B.graph.induce (Sum.inr '' A)).Reachable ⟨u.1.1, hu⟩ ⟨.inr (.inl s), hs⟩ := by
  cases w with
  | nil =>
    exfalso
    rcases hu with ⟨x, _, hx⟩
    rw [hv] at hx
    simp at hx
  | @cons _ z _ hadj w' =>
    by_cases hz : z.1.1 = .inl q
    · have hu_s : ∃ s : S, u.1.1 = .inr (.inl s) := by
        rcases hu with ⟨x, _, hx⟩
        rcases x with s | w₀
        · exact ⟨s, hx.symm⟩
        · exfalso
          have hadjB : B.graph.Adj (.inl q) (.inr (.inr w₀)) := by
            rw [← hz, hx]
            exact hadj.symm
          exact B.portal_no_W q w₀ hadjB
      obtain ⟨s, hs_eq⟩ := hu_s
      have hs : Sum.inr (.inl s) ∈ Sum.inr '' A := hs_eq ▸ hu
      refine ⟨s, hs, ?_⟩
      have heq : (⟨u.1.1, hu⟩ : ↑(Sum.inr '' A)) = ⟨.inr (.inl s), hs⟩ := Subtype.ext hs_eq
      rw [heq]
    · have hzA : z.1.1 ∈ Sum.inr '' A := by
        have hmem := z.2
        simp only [Set.mem_preimage, Set.mem_insert_iff] at hmem
        exact hmem.resolve_left hz
      obtain ⟨s, hs, hreach⟩ := walk_induce_to_S B q A hzA hv w'
      have hadjA : (B.graph.induce (Sum.inr '' A)).Adj ⟨u.1.1, hu⟩ ⟨z.1.1, hzA⟩ := hadj
      exact ⟨s, hs, hadjA.reachable.trans hreach⟩

theorem reducedGraph_cds_iff {P S W : Type*} (B : WiringBlock P S W) (q : P) (A : Set (S ⊕ W)) :
    IsConnectedDominatingSet (B.reducedGraph q)
        (Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A))) ↔
      (∀ w : W, Sum.inr w ∈ A ∨ ∃ x ∈ A, B.graph.Adj (.inr x) (.inr (.inr w))) ∧
      (∀ c : (B.graph.induce (Sum.inr '' A)).ConnectedComponent,
        ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A,
          (B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨_, hs⟩ = c) := by
  let D : Set (WiringBlock.reducedVerts P S W q) :=
    Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A))
  let q' : WiringBlock.reducedVerts P S W q := WiringBlock.reducedRoot P S W q
  have hq'_mem : q' ∈ D := Or.inl rfl
  constructor
  · rintro ⟨hconn, hdom⟩
    refine ⟨fun w => ?_, fun c => ?_⟩
    · rcases hdom ⟨.inr (.inr w), trivial⟩ with hw | ⟨u, hu, hadj⟩
      · left
        rcases hw with hq | ⟨x, hx, hxeq⟩
        · simp at hq
        · cases Sum.inr.inj hxeq
          exact hx
      · right
        rcases hu with hq | ⟨x, hx, hxeq⟩
        · exact False.elim (B.portal_no_W q w (by rw [← hq]; exact hadj))
        · refine ⟨x, hx, ?_⟩
          change B.graph.Adj u.1 (.inr (.inr w)) at hadj
          rwa [← hxeq] at hadj
    · obtain ⟨⟨y, hy⟩, hc⟩ := c.exists_rep
      have hy_red : y ∈ WiringBlock.reducedVerts P S W q := by
        obtain ⟨x, _, rfl⟩ := hy
        trivial
      let u : D := ⟨⟨y, hy_red⟩, Or.inr hy⟩
      let v : D := ⟨q', hq'_mem⟩
      obtain ⟨walk⟩ := hconn u v
      obtain ⟨s, hs, hreach⟩ := walk_induce_to_S B q A hy rfl walk
      refine ⟨s, hs, ?_⟩
      rw [← hc]
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
  · rintro ⟨hdomW, hcompS⟩
    refine ⟨?_, fun v => ?_⟩
    · have : Nonempty D := ⟨⟨q', hq'_mem⟩⟩
      let hom : B.graph.induce (Sum.inr '' A) →g (B.reducedGraph q).induce D :=
        { toFun := fun ⟨y, hy⟩ =>
            ⟨⟨y, by obtain ⟨x, _, rfl⟩ := hy; trivial⟩, Or.inr hy⟩
          map_rel' := fun hadj => hadj }
      have hreach_q : ∀ u : D, ((B.reducedGraph q).induce D).Reachable ⟨q', hq'_mem⟩ u := by
        intro u
        rcases u.2 with hq | hy
        · have hu : u = ⟨q', hq'_mem⟩ := Subtype.ext (Subtype.ext hq)
          rw [hu]
        · obtain ⟨s, hs, hreach⟩ :=
            hcompS ((B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨u.1.1, hy⟩)
          have hreach' : (B.graph.induce (Sum.inr '' A)).Reachable ⟨.inr (.inl s), hs⟩ ⟨u.1.1, hy⟩ :=
            SimpleGraph.ConnectedComponent.eq.mp hreach
          have hadj_qs :
              ((B.reducedGraph q).induce D).Adj ⟨q', hq'_mem⟩ (hom ⟨.inr (.inl s), hs⟩) := by
            change B.graph.Adj (.inl q) (.inr (.inl s))
            exact B.portal_complete_S q s
          exact hadj_qs.reachable.trans (hreach'.map hom)
      exact ⟨fun u v => (hreach_q u).symm.trans (hreach_q v)⟩
    · rcases hv : v.1 with p | (s | w)
      · left
        have hp : p = q := by simpa [WiringBlock.reducedVerts, hv] using v.2
        rw [hp] at hv
        change v.1 ∈ insert (.inl q) (Sum.inr '' A)
        rw [hv]
        exact Or.inl rfl
      · right
        refine ⟨q', hq'_mem, ?_⟩
        change B.graph.Adj (.inl q) v.1
        rw [hv]
        exact B.portal_complete_S q s
      · rcases hdomW w with hwA | ⟨x, hxA, hadj⟩
        · left
          change v.1 ∈ insert (.inl q) (Sum.inr '' A)
          rw [hv]
          exact Or.inr ⟨.inr w, hwA, rfl⟩
        · right
          refine ⟨⟨.inr x, trivial⟩, Or.inr ⟨x, hxA, rfl⟩, ?_⟩
          change B.graph.Adj (.inr x) v.1
          rw [hv]
          exact hadj

private lemma agreeOutsideS_symm {P S W : Type*} {B₁ B₂ : WiringBlock P S W}
    (h : B₁.AgreeOutsideS B₂) : B₂.AgreeOutsideS B₁ :=
  ⟨fun p₁ p₂ => (h.1 p₁ p₂).symm,
   fun p x => (h.2.1 p x).symm,
   fun s w => (h.2.2.1 s w).symm,
   fun w₁ w₂ => (h.2.2.2 w₁ w₂).symm⟩

private lemma isConnectedDominatingSet_reduced_of_agree {P S W : Type*}
    (B₁ B₂ : WiringBlock P S W) (hagree : B₁.AgreeOutsideS B₂) (q : P)
    {D : Set (WiringBlock.reducedVerts P S W q)}
    (hq : WiringBlock.reducedRoot P S W q ∈ D)
    (hD : IsConnectedDominatingSet (B₁.reducedGraph q) D) :
    IsConnectedDominatingSet (B₂.reducedGraph q) D := by
  let q' : WiringBlock.reducedVerts P S W q := WiringBlock.reducedRoot P S W q
  refine ⟨?_, fun v => ?_⟩
  · have : Nonempty D := ⟨⟨q', hq⟩⟩
    have hwalk : ∀ {u v : D},
        ((B₁.reducedGraph q).induce D).Walk u v → v = ⟨q', hq⟩ →
        ((B₂.reducedGraph q).induce D).Reachable u ⟨q', hq⟩ := by
      intro u v walk hv_eq
      induction walk with
      | nil => rw [hv_eq]
      | @cons a b _ hadj _ ih =>
        rcases ha : a.1.1 with p | (s | w₀)
        · have hp : p = q := by simpa [WiringBlock.reducedVerts, ha] using a.1.2
          rw [hp] at ha
          have ha_eq : a = ⟨q', hq⟩ := Subtype.ext (Subtype.ext ha)
          rw [ha_eq]
        · have hadj_q : ((B₂.reducedGraph q).induce D).Adj a ⟨q', hq⟩ := by
            change B₂.graph.Adj a.1.1 (.inl q)
            rw [ha]
            exact (B₂.portal_complete_S q s).symm
          exact hadj_q.reachable
        · have hadj₂ : ((B₂.reducedGraph q).induce D).Adj a b := by
            change B₂.graph.Adj a.1.1 b.1.1
            change B₁.graph.Adj a.1.1 b.1.1 at hadj
            rw [ha] at hadj ⊢
            rcases hb : b.1.1 with pb | (sb | wb)
            · exact False.elim (B₁.portal_no_W pb w₀ (hb ▸ hadj.symm))
            · exact (hagree.2.2.1 sb w₀).mp (hb ▸ hadj.symm) |>.symm
            · exact (hagree.2.2.2 w₀ wb).mp (hb ▸ hadj)
          exact hadj₂.reachable.trans (ih hv_eq)
    have hreach_q : ∀ u : D, ((B₂.reducedGraph q).induce D).Reachable u ⟨q', hq⟩ := fun u =>
      hwalk (hD.1 u ⟨q', hq⟩).some rfl
    exact ⟨fun u v => (hreach_q u).trans (hreach_q v).symm⟩
  · rcases hv : v.1 with p | (s | w)
    · left
      have hp : p = q := by simpa [WiringBlock.reducedVerts, hv] using v.2
      rw [hp] at hv
      have hv_eq : v = q' := Subtype.ext hv
      rwa [hv_eq]
    · right
      refine ⟨q', hq, ?_⟩
      change B₂.graph.Adj (.inl q) v.1
      rw [hv]
      exact B₂.portal_complete_S q s
    · rcases hD.2 v with hvD | ⟨u, huD, hadj⟩
      · exact Or.inl hvD
      · right
        refine ⟨u, huD, ?_⟩
        change B₂.graph.Adj u.1 v.1
        change B₁.graph.Adj u.1 v.1 at hadj
        rw [hv] at hadj ⊢
        rcases hu : u.1 with pu | (su | wu)
        · exact False.elim (B₁.portal_no_W pu w (hu ▸ hadj))
        · exact (hagree.2.2.1 su w).mp (hu ▸ hadj)
        · exact (hagree.2.2.2 wu w).mp (hu ▸ hadj)

theorem rootedConnectedDomNumber_indep_of_S {P S W : Type*} [Finite P] [Finite S] [Finite W]
    (B₁ B₂ : WiringBlock P S W) (hagree : B₁.AgreeOutsideS B₂) (q : P) :
    rootedConnectedDomNumber (B₁.reducedGraph q) (WiringBlock.reducedRoot P S W q) =
      rootedConnectedDomNumber (B₂.reducedGraph q) (WiringBlock.reducedRoot P S W q) := by
  refine congrArg sInf (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨D, hD, hq, rfl⟩
    exact ⟨D, isConnectedDominatingSet_reduced_of_agree B₁ B₂ hagree q hq hD, hq, rfl⟩
  · rintro ⟨D, hD, hq, rfl⟩
    exact ⟨D, isConnectedDominatingSet_reduced_of_agree B₂ B₁ (agreeOutsideS_symm hagree) q hq hD,
      hq, rfl⟩

open Classical in
private lemma card_portal_set {P S W V_T : Type*} [Fintype P] [Fintype V_T] [DecidableEq V_T]
    {T : SimpleGraph.LooplessMultigraph V_T} (assign : ∀ i : V_T, T.Incidence i ≃ P)
    (E : Finset T.Edge) :
    ({ v : V_T × (P ⊕ S ⊕ W) |
        ∃ e ∈ E, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) } :
      Set (V_T × (P ⊕ S ⊕ W))).ncard = 2 * E.card := by
  let Dom := Σ e : E, { i : V_T // i ∈ T.ends e.1 }
  let f : Dom → V_T × (P ⊕ S ⊕ W) := fun ⟨e, i⟩ => (i.1, .inl (assign i.1 ⟨e.1, i.2⟩))
  have hf_inj : Function.Injective f := by
    rintro ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ heq
    have hi_eq : i₁.1 = i₂.1 := congrArg Prod.fst heq
    have hp_eq : Sum.inl (assign i₁.1 ⟨e₁.1, i₁.2⟩) =
        (Sum.inl (assign i₂.1 ⟨e₂.1, i₂.2⟩) : P ⊕ S ⊕ W) := congrArg Prod.snd heq
    cases i₁ with | mk i₁ hi₁ =>
    cases i₂ with | mk i₂ hi₂ =>
    dsimp [f] at hi_eq hp_eq
    subst hi_eq
    have hinc : (⟨e₁.1, hi₁⟩ : T.Incidence i₁) = ⟨e₂.1, hi₂⟩ :=
      (assign i₁).injective (Sum.inl.inj hp_eq)
    have he_eq : e₁ = e₂ := Subtype.ext (congrArg (Subtype.val : T.Incidence i₁ → T.Edge) hinc)
    subst he_eq
    rfl
  have hrange : Set.range f =
      { v : V_T × (P ⊕ S ⊕ W) |
        ∃ e ∈ E, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) } := by
    ext ⟨i, x⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨⟨e, he⟩, ⟨i', hi'⟩⟩, heq⟩
      have hi_eq : i' = i := congrArg Prod.fst heq
      subst hi_eq
      exact ⟨e, he, hi', (congrArg Prod.snd heq).symm⟩
    · rintro ⟨e, he, hi, hx⟩
      exact ⟨⟨⟨e, he⟩, ⟨i, hi⟩⟩, Prod.ext rfl hx.symm⟩
  have h_end_card : ∀ e : T.Edge, Fintype.card { i : V_T // i ∈ T.ends e } = 2 := by
    intro e
    have hex : ∃ a b : V_T, T.ends e = s(a, b) := by
      induction (T.ends e) using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
    obtain ⟨a, b, hab⟩ := hex
    have hne : a ≠ b := by
      intro heq
      subst heq
      exact T.loopless e (by rw [hab]; simp)
    let eqv : { i : V_T // i ∈ T.ends e } ≃ Bool :=
      { toFun := fun i => decide (i.1 = a)
        invFun := fun b' => if b' then ⟨a, by rw [hab]; simp⟩ else ⟨b, by rw [hab]; simp⟩
        left_inv := fun ⟨i, hi⟩ => by
          rw [hab, Sym2.mem_iff] at hi
          rcases hi with rfl | rfl
          · simp
          · simp [hne.symm]
        right_inv := fun b' => by cases b' <;> simp [hne.symm] }
    rw [Fintype.card_congr eqv, Fintype.card_bool]
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f hf_inj).symm,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [h_end_card, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_comm]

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
  · -- Upper bound: construct a CDS of G from a min rooted CDS of B' and a spanning tree of T
    obtain ⟨D, hD_cds, hq'_mem, hD_card⟩ := exists_min_rooted_cds hB'_conn q'
    let A : Set (S ⊕ W) := { x : S ⊕ W | ⟨.inr x, trivial⟩ ∈ D }
    have hD_eq : D = Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A)) := by
      ext ⟨v, hv⟩
      rcases v with p | x
      · have hv_eq : (⟨.inl p, hv⟩ : WiringBlock.reducedVerts P S W q) = q' :=
          Subtype.ext (congrArg Sum.inl hv)
        rw [hv_eq]
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_image, q']
        constructor
        · intro h; left; rfl
        · intro _; exact hq'_mem
      · simp [A]
    have hA_props := (reducedGraph_cds_iff B q A).mp (hD_eq ▸ hD_cds)
    have hD_ncard : D.ncard = 1 + A.ncard := by
      let fA : S ⊕ W → WiringBlock.reducedVerts P S W q := fun x => ⟨.inr x, trivial⟩
      have hfA_inj : Function.Injective fA := fun x y h => by
        cases h
        rfl
      have hD_union : D = insert q' (fA '' A) := by
        ext ⟨v, hv⟩
        rcases v with p | x
        · have hv_eq : (⟨.inl p, hv⟩ : WiringBlock.reducedVerts P S W q) = q' :=
            Subtype.ext (congrArg Sum.inl hv)
          rw [hv_eq]
          simp [hq'_mem]
        · constructor
          · intro hx
            exact Or.inr ⟨x, hx, rfl⟩
          · rintro (h | ⟨y, hy, hyx⟩)
            · dsimp [q'] at h
              cases h
            · obtain rfl : y = x := by dsimp [fA] at hyx; cases hyx; rfl
              exact hy
      have hq'_notMem : q' ∉ fA '' A := by
        rintro ⟨x, _, hx⟩
        dsimp [q', fA] at hx
        cases hx
      rw [hD_union, Set.ncard_insert_of_notMem hq'_notMem,
        Set.ncard_image_of_injective A hfA_inj, Nat.add_comm]
    obtain ⟨ST, hST_le, hST_tree⟩ := hT.exists_isTree_le
    let fE : Sym2 V_T → T.Edge := fun e_sym =>
      if h : e_sym ∈ ST.edgeSet then
        Classical.choose (by
          induction e_sym using Sym2.ind with
          | _ a b =>
            exact (hST_le h).2 : ∃ e : T.Edge, T.ends e = e_sym)
      else
        Classical.choose (by
          have : ∃ e : T.Edge, True := by
            obtain ⟨i₀⟩ := hT.nonempty
            have hex : ∃ j₀ : V_T, j₀ ≠ i₀ := by
              by_contra hnone
              push Not at hnone
              have hcard : Fintype.card V_T ≤ 1 := by
                rw [Fintype.card_le_one_iff]
                intro a b
                rw [hnone a, hnone b]
              omega
            obtain ⟨j₀, hj₀⟩ := hex
            obtain ⟨w⟩ := hT.preconnected i₀ j₀
            cases w with
            | nil => exact absurd rfl hj₀
            | cons hadj _ => exact ⟨hadj.2.choose, trivial⟩
          exact this)
    have hfE_ends : ∀ e_sym ∈ ST.edgeFinset, T.ends (fE e_sym) = e_sym := by
      intro e_sym he
      have he' : e_sym ∈ ST.edgeSet := ST.mem_edgeFinset.mp he
      dsimp only [fE]
      rw [dite_eq_left he']
      exact Classical.choose_spec (by
        induction e_sym using Sym2.ind with
        | _ a b => exact (hST_le he').2 : ∃ e : T.Edge, T.ends e = e_sym)
    let E_T : Finset T.Edge := ST.edgeFinset.image fE
    have hET_card : E_T.card = Fintype.card V_T - 1 := by
      have hinj : Set.InjOn fE (ST.edgeFinset : Set (Sym2 V_T)) := by
        intro e₁ he₁ e₂ he₂ heq
        rw [← hfE_ends e₁ he₁, ← hfE_ends e₂ he₂, heq]
      rw [Finset.card_image_of_injOn hinj]
      have hcard := hST_tree.card_edgeFinset
      omega
    let P_C : Set (V_T × (P ⊕ S ⊕ W)) :=
      { v | ∃ e ∈ E_T, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) }
    let R_C : Set (V_T × (P ⊕ S ⊕ W)) := Set.univ ×ˢ (Sum.inr '' A)
    let C : Set (V_T × (P ⊕ S ⊕ W)) := P_C ∪ R_C
    have hP_nonempty_block : ∀ i : V_T, ∃ p : P, (i, .inl p) ∈ P_C := by
      intro i
      have hex_j : ∃ j : V_T, j ≠ i := by
        by_contra hnone
        push Not at hnone
        have hcard : Fintype.card V_T ≤ 1 := by
          rw [Fintype.card_le_one_iff]
          intro a b
          rw [hnone a, hnone b]
        omega
      obtain ⟨j, hji⟩ := hex_j
      obtain ⟨w⟩ := hST_tree.connected i j
      cases w with
      | nil => exact absurd rfl hji
      | @cons _ k _ hadj _ =>
        have he_mem : s(i, k) ∈ ST.edgeFinset := ST.mem_edgeFinset.mpr hadj
        let e := fE s(i, k)
        have he_ET : e ∈ E_T := Finset.mem_image_of_mem fE he_mem
        have he_ends : T.ends e = s(i, k) := hfE_ends s(i, k) he_mem
        have hi : i ∈ T.ends e := by rw [he_ends]; simp
        exact ⟨assign i ⟨e, hi⟩, e, he_ET, hi, rfl⟩
    have hC_cds : IsConnectedDominatingSet G C := by
      refine ⟨?_, fun ⟨i, x⟩ => ?_⟩
      · obtain ⟨i₀⟩ := hT.nonempty
        obtain ⟨p₀, hp₀⟩ := hP_nonempty_block i₀
        have : Nonempty C := ⟨⟨(i₀, .inl p₀), Or.inl hp₀⟩⟩
        have hreach_portals : ∀ (i j : V_T) (pi pj : P)
            (hpi : (i, .inl pi) ∈ P_C) (hpj : (j, .inl pj) ∈ P_C),
            (G.induce C).Reachable ⟨(i, .inl pi), Or.inl hpi⟩ ⟨(j, .inl pj), Or.inl hpj⟩ := by
          intro i j pi pj hpi hpj
          obtain ⟨w⟩ := hST_tree.connected i j
          have hwalk_reach : ∀ {u v : V_T} (w' : ST.Walk u v) (pa pb : P)
              (hpa : (u, .inl pa) ∈ P_C) (hpb : (v, .inl pb) ∈ P_C),
              (G.induce C).Reachable ⟨(u, .inl pa), Or.inl hpa⟩ ⟨(v, .inl pb), Or.inl hpb⟩ := by
            intro u v w'
            induction w' with
            | nil =>
              intro pa pb _ _
              by_cases h : pa = pb
              · subst h
                exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, B.portal_clique pa pb h⟩)
            | @cons a b c hadj _ ih =>
              intro pa pb hpa hpb
              have he_mem : s(a, b) ∈ ST.edgeFinset := ST.mem_edgeFinset.mpr hadj
              let e := fE s(a, b)
              have he_ET : e ∈ E_T := Finset.mem_image_of_mem fE he_mem
              have he_ends : T.ends e = s(a, b) := hfE_ends s(a, b) he_mem
              have ha : a ∈ T.ends e := by rw [he_ends]; simp
              have hb : b ∈ T.ends e := by rw [he_ends]; simp
              let qa := assign a ⟨e, ha⟩
              let qb := assign b ⟨e, hb⟩
              have hqa : (a, .inl qa) ∈ P_C := ⟨e, he_ET, ha, rfl⟩
              have hqb : (b, .inl qb) ∈ P_C := ⟨e, he_ET, hb, rfl⟩
              have h1 : (G.induce C).Reachable ⟨(a, .inl pa), Or.inl hpa⟩
                  ⟨(a, .inl qa), Or.inl hqa⟩ := by
                by_cases h : pa = qa
                · subst h; exact SimpleGraph.Reachable.refl _
                · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, B.portal_clique pa qa h⟩)
              have h2 : (G.induce C).Adj ⟨(a, .inl qa), Or.inl hqa⟩
                  ⟨(b, .inl qb), Or.inl hqb⟩ :=
                Or.inr ⟨ST.ne_of_adj hadj, qa, qb, rfl, rfl, e, ha, hb, rfl, rfl⟩
              exact (h1.trans h2.reachable).trans (ih qb pb hqb hpb)
          exact hwalk_reach w pi pj hpi hpj
        have hreach_base : ∀ u : C,
            (G.induce C).Reachable ⟨(i₀, .inl p₀), Or.inl hp₀⟩ u := by
          intro ⟨⟨i, x⟩, hxC⟩
          rcases hxC with hxP | ⟨_, hxA⟩
          · obtain ⟨e, he, hi, hxe⟩ := hxP
            have hpt : (⟨(i, x), Or.inl ⟨e, he, hi, hxe⟩⟩ : C) =
                ⟨(i, .inl (assign i ⟨e, hi⟩)), Or.inl ⟨e, he, hi, rfl⟩⟩ :=
              Subtype.ext (Prod.ext rfl hxe)
            rw [hpt]
            exact hreach_portals i₀ i p₀ (assign i ⟨e, hi⟩) hp₀ ⟨e, he, hi, rfl⟩
          · obtain ⟨pi, hpi⟩ := hP_nonempty_block i
            obtain ⟨s, hs, hcomp⟩ :=
              hA_props.2 ((B.graph.induce (Sum.inr '' A)).connectedComponentMk ⟨x, hxA⟩)
            have hreachA : (B.graph.induce (Sum.inr '' A)).Reachable ⟨.inr (.inl s), hs⟩ ⟨x, hxA⟩ :=
              SimpleGraph.ConnectedComponent.eq.mp hcomp
            let homA : B.graph.induce (Sum.inr '' A) →g G.induce C :=
              { toFun := fun ⟨y, hy⟩ => ⟨(i, y), Or.inr ⟨Set.mem_univ i, hy⟩⟩
                map_rel' := fun hadj => Or.inl ⟨rfl, hadj⟩ }
            have hadj_ps : (G.induce C).Adj ⟨(i, .inl pi), Or.inl hpi⟩
                (homA ⟨.inr (.inl s), hs⟩) :=
              Or.inl ⟨rfl, B.portal_complete_S pi s⟩
            exact (hreach_portals i₀ i p₀ pi hp₀ hpi).trans
              (hadj_ps.reachable.trans (hreachA.map homA))
        exact ⟨fun u v => (hreach_base u).symm.trans (hreach_base v)⟩
      · rcases x with p | (s | w)
        · obtain ⟨p_i, hp_i⟩ := hP_nonempty_block i
          by_cases h : p = p_i
          · subst h
            exact Or.inl (Or.inl hp_i)
          · exact Or.inr ⟨(i, .inl p_i), Or.inl hp_i, Or.inl ⟨rfl, B.portal_clique p_i p (Ne.symm h)⟩⟩
        · obtain ⟨p_i, hp_i⟩ := hP_nonempty_block i
          exact Or.inr ⟨(i, .inl p_i), Or.inl hp_i, Or.inl ⟨rfl, B.portal_complete_S p_i s⟩⟩
        · rcases hA_props.1 w with hw | ⟨y, hy, hadj⟩
          · exact Or.inl (Or.inr ⟨Set.mem_univ i, ⟨.inr w, hw, rfl⟩⟩)
          · exact Or.inr ⟨(i, .inr y), Or.inr ⟨Set.mem_univ i, ⟨y, hy, rfl⟩⟩, Or.inl ⟨rfl, hadj⟩⟩
    have hdisj : Disjoint P_C R_C := by
      rw [Set.disjoint_left]
      rintro ⟨i, x⟩ ⟨_, _, _, h1⟩ ⟨_, ⟨y, _, h2⟩⟩
      rw [h1] at h2
      simp at h2
    have hP_card : P_C.ncard = 2 * E_T.card := card_portal_set assign E_T
    have hR_card : R_C.ncard = Fintype.card V_T * A.ncard := by
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
        Set.ncard_image_of_injective A Sum.inr_injective]
    have hC_card : C.ncard =
        (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T - 2 := by
      rw [Set.ncard_union_eq hdisj, hP_card, hET_card, hR_card]
      have hA_card : 1 + A.ncard = rootedConnectedDomNumber B' q' := by
        rw [← hD_ncard, hD_card]
      have hmul : (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T =
          (A.ncard + 2) * Fintype.card V_T := by
        rw [← hA_card]
        ring_nf
      rw [hmul, Nat.add_mul, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (Fintype.card V_T) A.ncard]
      omega
    exact hC_card ▸ connectedDomNumber_le_ncard hC_cds
  · -- Lower bound: take a min CDS C of G
    obtain ⟨C, hC_cds, hC_card⟩ := exists_min_connectedDominatingSet hG_conn
    rw [← hC_card]
    let C_P : Set (V_T × (P ⊕ S ⊕ W)) := { v ∈ C | ∃ p : P, v.2 = .inl p }
    let C_R : Set (V_T × (P ⊕ S ⊕ W)) := { v ∈ C | ∃ x : S ⊕ W, v.2 = .inr x }
    have hC_eq : C = C_P ∪ C_R := by
      ext ⟨i, x⟩
      rcases x with p | (s | w) <;> simp [C_P, C_R]
    have hdisj : Disjoint C_P C_R := by
      rw [Set.disjoint_left]
      rintro ⟨i, x⟩ ⟨_, p, hp⟩ ⟨_, y, hy⟩
      rw [hp] at hy
      simp at hy
    let A : V_T → Set (S ⊕ W) := fun i => { x : S ⊕ W | (i, .inr x) ∈ C }
    have hA_domW : ∀ (i : V_T) (w : W),
        Sum.inr w ∈ A i ∨ ∃ x ∈ A i, B.graph.Adj (.inr x) (.inr (.inr w)) := by
      intro i w
      rcases hC_cds.2 (i, .inr (.inr w)) with hw | ⟨⟨j, y⟩, hyC, hadj⟩
      · exact Or.inl hw
      · rcases hadj with ⟨hji, hadjB⟩ | ⟨_, _, _, _, hy_eq, _⟩
        · dsimp at hji
          obtain rfl : j = i := hji
          rcases y with p | x
          · exact False.elim (B.portal_no_W p w hadjB)
          · exact Or.inr ⟨x, hyC, hadjB⟩
        · simp at hy_eq
    have hA_nonempty : ∀ i : V_T, (A i).Nonempty := by
      intro i
      obtain ⟨w₀⟩ := B.nonemptyW
      rcases hA_domW i w₀ with hw | ⟨x, hx, _⟩
      · exact ⟨.inr w₀, hw⟩
      · exact ⟨x, hx⟩
    have hCR_card : C_R.ncard = ∑ i : V_T, (A i).ncard := by
      let eqv : C_R ≃ Σ i : V_T, A i :=
        { toFun := fun ⟨⟨i, y⟩, hyC, hyR⟩ => match y, hyC, hyR with
            | .inl _, _, h => False.elim (by obtain ⟨_, h'⟩ := h; simp at h')
            | .inr x, hyC, _ => ⟨i, ⟨x, hyC⟩⟩
          invFun := fun ⟨i, ⟨x, hx⟩⟩ => ⟨(i, .inr x), hx, x, rfl⟩
          left_inv := fun ⟨⟨i, y⟩, _, _, hy⟩ => by
            cases y with
            | inl _ => simp at hy
            | inr _ => rfl
          right_inv := fun ⟨i, ⟨x, hx⟩⟩ => rfl }
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr eqv ▸ by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hA_rcd : ∀ i : V_T, rootedConnectedDomNumber B' q' ≤ 1 + (A i).ncard := by
      intro i
      have hcomp : ∀ c : (B.graph.induce (Sum.inr '' A i)).ConnectedComponent,
          ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A i,
            (B.graph.induce (Sum.inr '' A i)).connectedComponentMk ⟨_, hs⟩ = c := by
        intro c
        obtain ⟨⟨y₀, hy₀⟩, hc⟩ := c.exists_rep
        obtain ⟨x₀, hx₀A, rfl⟩ := hy₀
        have hex_j : ∃ j : V_T, j ≠ i := by
          by_contra hnone
          push Not at hnone
          have hcard : Fintype.card V_T ≤ 1 := by
            rw [Fintype.card_le_one_iff]
            intro a b
            rw [hnone a, hnone b]
          omega
        obtain ⟨j, hji⟩ := hex_j
        obtain ⟨y₁, hy₁A⟩ := hA_nonempty j
        obtain ⟨walk⟩ := hC_cds.1 ⟨(i, .inr x₀), hx₀A⟩ ⟨(j, .inr y₁), hy₁A⟩
        have hexit : ∀ {u v : C} (hu_i : u.1.1 = i) (hu_r : ∃ x, u.1.2 = .inr x)
            (hv_ne : v.1.1 ≠ i) (w : (G.induce C).Walk u v),
            ∃ s : S, ∃ hs : Sum.inr (.inl s) ∈ Sum.inr '' A i,
              (B.graph.induce (Sum.inr '' A i)).Reachable
                ⟨u.1.2, by obtain ⟨x, hx⟩ := hu_r; exact ⟨x, by simp [A, ← hu_i, ← hx, u.2], hx.symm⟩⟩
                ⟨.inr (.inl s), hs⟩ := by
          intro u v hu_i hu_r hv_ne w
          induction w with
          | nil => exact absurd hu_i hv_ne
          | @cons a b _ hadj _ ih =>
            change G.Adj a.1 b.1 at hadj
            by_cases hb : b.1.1 = i ∧ ∃ x', b.1.2 = .inr x'
            · obtain ⟨hb_i, x', hb_x⟩ := hb
              obtain ⟨s, hs, hreach⟩ := ih hb_i ⟨x', hb_x⟩ hv_ne
              have hadjB : B.graph.Adj a.1.2 b.1.2 := by
                rcases hadj with ⟨_, hadjB⟩ | ⟨_, _, _, ha_eq, _⟩
                · exact hadjB
                · obtain ⟨x, hx⟩ := hu_r
                  rw [hx] at ha_eq
                  simp at ha_eq
              have ha_mem : a.1.2 ∈ Sum.inr '' A i := by
                obtain ⟨x, hx⟩ := hu_r
                exact ⟨x, by simp [A, ← hu_i, ← hx, a.2], hx.symm⟩
              have hb_mem : b.1.2 ∈ Sum.inr '' A i :=
                ⟨x', by simp [A, ← hb_i, ← hb_x, b.2], hb_x.symm⟩
              have hadj_ind :
                  (B.graph.induce (Sum.inr '' A i)).Adj ⟨a.1.2, ha_mem⟩ ⟨b.1.2, hb_mem⟩ :=
                hadjB
              exact ⟨s, hs, hadj_ind.reachable.trans hreach⟩
            · obtain ⟨x, hx⟩ := hu_r
              have hb_i : b.1.1 = i := by
                rcases hadj with ⟨hab, _⟩ | ⟨_, _, _, ha_eq, _⟩
                · exact hab.symm.trans hu_i
                · rw [hx] at ha_eq
                  simp at ha_eq
              have hb_p : ∃ p, b.1.2 = .inl p := by
                rcases hb_y : b.1.2 with p | x'
                · exact ⟨p, rfl⟩
                · exact False.elim (hb ⟨hb_i, x', hb_y⟩)
              obtain ⟨p, hp⟩ := hb_p
              have hadjB : B.graph.Adj (.inr x) (.inl p) := by
                rcases hadj with ⟨_, hadjB⟩ | ⟨hne, _⟩
                · rwa [← hx, ← hp]
                · exact False.elim (hne (hu_i.trans hb_i.symm))
              have hx_s : ∃ s : S, x = .inl s := by
                rcases x with s | w₀
                · exact ⟨s, rfl⟩
                · exact False.elim (B.portal_no_W p w₀ hadjB.symm)
              obtain ⟨s, rfl⟩ := hx_s
              have ha_mem : (.inl s : S ⊕ W) ∈ A i := by
                change (i, .inr (.inl s)) ∈ C
                rw [← hu_i, ← hx]
                exact a.2
              have hs : (Sum.inr (.inl s) : P ⊕ S ⊕ W) ∈ Sum.inr '' A i :=
                ⟨.inl s, ha_mem, rfl⟩
              refine ⟨s, hs, ?_⟩
              have heq : (⟨a.1.2, ⟨.inl s, ha_mem, hx.symm⟩⟩ :
                  ↑(Sum.inr '' A i : Set (P ⊕ S ⊕ W))) = ⟨.inr (.inl s), hs⟩ := Subtype.ext hx
              rw [heq]
        obtain ⟨s, hs, hreach⟩ := hexit rfl ⟨x₀, rfl⟩ hji walk
        refine ⟨s, hs, ?_⟩
        rw [← hc]
        exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
      let Di : Set (WiringBlock.reducedVerts P S W q) :=
        Subtype.val ⁻¹' (insert (.inl q) (Sum.inr '' A i))
      have hDi_cds : IsConnectedDominatingSet B' Di :=
        (reducedGraph_cds_iff B q (A i)).mpr ⟨hA_domW i, hcomp⟩
      have hDi_card : Di.ncard = 1 + (A i).ncard := by
        let fA : S ⊕ W → WiringBlock.reducedVerts P S W q := fun x => ⟨.inr x, trivial⟩
        have hfA_inj : Function.Injective fA := fun x y h => by cases h; rfl
        have hDi_union : Di = insert q' (fA '' A i) := by
          ext ⟨v, hv⟩
          rcases v with p | x
          · have hv_eq : (⟨.inl p, hv⟩ : WiringBlock.reducedVerts P S W q) = q' :=
              Subtype.ext (congrArg Sum.inl hv)
            rw [hv_eq]
            exact ⟨fun _ => Set.mem_insert q' _, fun _ => Or.inl rfl⟩
          · have hv_eq : (⟨.inr x, hv⟩ : WiringBlock.reducedVerts P S W q) = fA x := rfl
            rw [hv_eq]
            constructor
            · rintro (h | ⟨y, hy, hyx⟩)
              · cases h
              · cases Sum.inr.inj hyx
                exact Or.inr ⟨_, hy, rfl⟩
            · rintro (h | ⟨y, hy, hyx⟩)
              · exact False.elim (by cases congrArg Subtype.val h)
              · exact Or.inr ⟨y, hy, congrArg Subtype.val hyx⟩
        have hq'_notMem : q' ∉ fA '' A i := by
          rintro ⟨x, _, hx⟩
          dsimp [q', fA] at hx
          cases hx
        rw [hDi_union, Set.ncard_insert_of_notMem hq'_notMem,
          Set.ncard_image_of_injective (A i) hfA_inj, Nat.add_comm]
      calc rootedConnectedDomNumber B' q'
        _ ≤ Di.ncard := rootedConnectedDomNumber_le_ncard hDi_cds (Or.inl rfl)
        _ = 1 + (A i).ncard := hDi_card
    -- Portal lower bound via the quotient/block graph H_C on V_T
    let H_C : SimpleGraph V_T :=
      { Adj := fun i j => i ≠ j ∧
          ∃ (e : T.Edge) (hi : i ∈ T.ends e) (hj : j ∈ T.ends e),
            T.ends e = s(i, j) ∧
            (i, .inl (assign i ⟨e, hi⟩)) ∈ C ∧ (j, .inl (assign j ⟨e, hj⟩)) ∈ C
        symm := ⟨by
          rintro i j ⟨hne, e, hi, hj, hends, hci, hcj⟩
          exact ⟨hne.symm, e, hj, hi, hends.trans Sym2.eq_swap, hcj, hci⟩⟩
        loopless := ⟨by
          intro i ⟨hne, _⟩
          exact hne rfl⟩ }
    have hHC_conn : H_C.Connected := by
      have : Nonempty V_T := hT.nonempty
      refine ⟨fun i j => ?_⟩
      obtain ⟨xi, hxi⟩ := hA_nonempty i
      obtain ⟨xj, hxj⟩ := hA_nonempty j
      obtain ⟨walk⟩ := hC_cds.1 ⟨(i, .inr xi), hxi⟩ ⟨(j, .inr xj), hxj⟩
      have hreach : ∀ {u v : C} (w : (G.induce C).Walk u v), H_C.Reachable u.1.1 v.1.1 := by
        intro u v w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b _ hadj _ ih =>
          change G.Adj a.1 b.1 at hadj
          by_cases hab : a.1.1 = b.1.1
          · rwa [hab]
          · have hadj_HC : H_C.Adj a.1.1 b.1.1 := by
              rcases hadj with ⟨hab', _⟩ | ⟨hne, p₁, p₂, hp₁, hp₂, e, ha, hb, ha₁, ha₂⟩
              · exact absurd hab' hab
              · refine ⟨hne, e, ha, hb, sym2_eq_mk_of_ne hne ha hb, ?_, ?_⟩
                · rw [ha₁, ← hp₁]; exact a.2
                · rw [ha₂, ← hp₂]; exact b.2
            exact hadj_HC.reachable.trans ih
      exact hreach walk
    have hHC_edge : ∀ e_sym ∈ H_C.edgeFinset,
        ∃ e : T.Edge, T.ends e = e_sym ∧
          ∀ (i : V_T) (hi : i ∈ T.ends e), (i, .inl (assign i ⟨e, hi⟩)) ∈ C := by
      intro e_sym he
      have he' : e_sym ∈ H_C.edgeSet := H_C.mem_edgeFinset.mp he
      induction e_sym using Sym2.ind with
      | _ a b =>
        obtain ⟨hne, e, ha, hb, hends, hca, hcb⟩ := he'
        refine ⟨e, hends, fun i hi => ?_⟩
        have hi' : i ∈ s(a, b) := hends ▸ hi
        rw [Sym2.mem_iff] at hi'
        rcases hi' with rfl | rfl
        · exact hca
        · exact hcb
    choose gE hgE_ends hgE_mem using fun e_sym : ↑H_C.edgeFinset => hHC_edge e_sym.1 e_sym.2
    let E_C : Finset T.Edge := Finset.univ.image gE
    have hEC_card : Fintype.card V_T - 1 ≤ E_C.card := by
      have hinj : Function.Injective gE := by
        intro e₁ e₂ heq
        exact Subtype.ext (by rw [← hgE_ends e₁, ← hgE_ends e₂, heq])
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_coe]
      have hvert := hHC_conn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hvert
      omega
    let P_sub : Set (V_T × (P ⊕ S ⊕ W)) :=
      { v | ∃ e ∈ E_C, ∃ h : v.1 ∈ T.ends e, v.2 = .inl (assign v.1 ⟨e, h⟩) }
    have hP_sub_le : P_sub ⊆ C_P := by
      rintro ⟨i, x⟩ ⟨e, heEC, hi, hx⟩
      dsimp at hi hx
      rw [hx]
      rw [Finset.mem_image] at heEC
      obtain ⟨e_sym, _, rfl⟩ := heEC
      exact ⟨hgE_mem e_sym i hi, assign i ⟨gE e_sym, hi⟩, rfl⟩
    have hP_sub_card : P_sub.ncard = 2 * E_C.card := card_portal_set assign E_C
    have hCP_ge : 2 * Fintype.card V_T - 2 ≤ C_P.ncard := by
      have hle : P_sub.ncard ≤ C_P.ncard := Set.ncard_le_ncard hP_sub_le (Set.toFinite C_P)
      omega
    have hCR_ge : (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T ≤ C_R.ncard := by
      rw [hCR_card]
      calc (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T
        _ = ∑ _i : V_T, (rootedConnectedDomNumber B' q' - 1) := by
            simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ i : V_T, (A i).ncard := Finset.sum_le_sum fun i _ => by
            have := hA_rcd i
            omega
    have hC_ge : (2 * Fintype.card V_T - 2) +
        (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T ≤ C.ncard := by
      rw [hC_eq, Set.ncard_union_eq hdisj]
      exact Nat.add_le_add hCP_ge hCR_ge
    have hid : (rootedConnectedDomNumber B' q' + 1) * Fintype.card V_T - 2 =
        (2 * Fintype.card V_T - 2) +
          (rootedConnectedDomNumber B' q' - 1) * Fintype.card V_T := by
      obtain ⟨k, hk⟩ : ∃ k, rootedConnectedDomNumber B' q' = k + 1 :=
        ⟨rootedConnectedDomNumber B' q' - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel]
      rw [show k + 1 + 1 = k + 2 by omega, Nat.add_mul]
      omega
    dsimp only [B', q'] at hid hC_ge
    exact hid ▸ hC_ge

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
