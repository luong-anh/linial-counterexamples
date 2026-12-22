module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic

/-! # Finite loopless multigraphs and regular wiring families

Defines finite loopless multigraphs (`LooplessMultigraph`), their degrees, regularity, underlying
simple graph and connectedness, together with the `2`-regular (`cycleWiring`) and `3`-regular
(`cubicWiring`) families used in block wiring.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-- A finite loopless undirected multigraph on vertex type `V`. -/
structure LooplessMultigraph (V : Type u) where
  /-- The type of edges. -/
  Edge : Type u
  [fintypeEdge : Fintype Edge]
  [decidableEqEdge : DecidableEq Edge]
  /-- The unordered pair of endpoints of each edge. -/
  ends : Edge → Sym2 V
  /-- Every edge has two distinct endpoints (no self-loops). -/
  loopless : ∀ e : Edge, ¬ (ends e).IsDiag

attribute [instance] LooplessMultigraph.fintypeEdge LooplessMultigraph.decidableEqEdge

namespace LooplessMultigraph

variable {V : Type*} (T : LooplessMultigraph V)

/-- Edges of `T` incident with vertex `v` (each edge occurs once per endpoint since `T` is
loopless). -/
def Incidence (v : V) : Type _ :=
  { e : T.Edge // v ∈ T.ends e }

instance [DecidableEq V] (v : V) : Fintype (T.Incidence v) :=
  inferInstanceAs (Fintype { e : T.Edge // v ∈ T.ends e })

instance [DecidableEq V] (v : V) : DecidableEq (T.Incidence v) :=
  inferInstanceAs (DecidableEq { e : T.Edge // v ∈ T.ends e })

/-- The other endpoint of an incident edge at `v`. -/
noncomputable def otherEnd [DecidableEq V] {v : V} (inc : T.Incidence v) : V :=
  Sym2.Mem.other inc.2

theorem otherEnd_ne [DecidableEq V] {v : V} (inc : T.Incidence v) : T.otherEnd inc ≠ v :=
  Sym2.other_ne (T.loopless inc.1) inc.2

/-- The degree of vertex `v` in `T`. -/
def degree [DecidableEq V] (v : V) : ℕ :=
  Fintype.card (T.Incidence v)

/-- `T` is `p`-regular if every vertex has degree `p`. -/
def IsRegularOfDegree [DecidableEq V] (p : ℕ) : Prop :=
  ∀ v : V, T.degree v = p

/-- The underlying simple graph of `T`, joining distinct vertices sharing at least one edge. -/
def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e : T.Edge, T.ends e = s(u, v)
  symm := ⟨by
    intro u v ⟨hne, e, he⟩
    exact ⟨hne.symm, e, by simpa [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨by
    intro v ⟨hne, _⟩
    exact hne rfl⟩

/-- `T` is connected if its underlying simple graph is connected. -/
def Connected : Prop :=
  T.toSimpleGraph.Connected

/-- View a finite simple graph as a loopless multigraph. -/
def ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : LooplessMultigraph V where
  Edge := G.edgeFinset
  ends e := e.1
  loopless e := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp e.2)

theorem degree_ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph G).degree v = G.degree v := by
  let e : (ofSimpleGraph G).Incidence v ≃ G.incidenceSet v :=
    { toFun := fun ⟨⟨x, hx⟩, hv⟩ => ⟨x, G.mem_edgeFinset.mp hx, hv⟩
      invFun := fun ⟨x, hx, hv⟩ => ⟨⟨x, G.mem_edgeFinset.mpr hx⟩, hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact (Fintype.card_congr e).trans (G.card_incidenceSet_eq_degree v)

theorem connected_ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (ofSimpleGraph G).Connected ↔ G.Connected := by
  have h : (ofSimpleGraph G).toSimpleGraph = G := by
    ext u v
    refine ⟨?_, fun hadj => ⟨G.ne_of_adj hadj, ⟨s(u, v), G.mem_edgeFinset.mpr hadj⟩, rfl⟩⟩
    rintro ⟨_, e, he⟩
    have hmem : (ofSimpleGraph G).ends e ∈ G.edgeSet := G.mem_edgeFinset.mp e.2
    rw [he] at hmem
    exact G.mem_edgeSet.mp hmem
  rw [Connected, h]

/-- The `p`-edge dipole on two vertices. -/
def dipole (p : ℕ) : LooplessMultigraph (Fin 2) where
  Edge := Fin p
  ends _ := s(0, 1)
  loopless _ := by simp [Sym2.mk_isDiag_iff]

theorem dipole_isRegularOfDegree (p : ℕ) : (dipole p).IsRegularOfDegree p := by
  intro v
  have hv : ∀ e : Fin p, v ∈ (dipole p).ends e := by
    intro _
    fin_cases v <;> simp [dipole]
  let equiv : (dipole p).Incidence v ≃ Fin p := Equiv.subtypeUnivEquiv hv
  rw [degree, Fintype.card_congr equiv, Fintype.card_fin]

theorem dipole_connected {p : ℕ} (hp : 1 ≤ p) : (dipole p).Connected := by
  rw [Connected]
  refine ⟨fun u v => ?_⟩
  have h01 : (dipole p).toSimpleGraph.Adj 0 1 := ⟨by decide, ⟨0, hp⟩, rfl⟩
  fin_cases u <;> fin_cases v
  · exact Reachable.rfl
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact Reachable.rfl

/-- Connected `2`-regular loopless multigraph on `L ≥ 2` vertices: the `2`-edge dipole for
`L = 2` and the cycle `C_L` for `L ≥ 3`. -/
def cycleWiring (L : ℕ) : LooplessMultigraph (Fin L) :=
  if h : L = 2 then
    { Edge := Fin 2
      ends := fun _ => s(⟨0, by omega⟩, ⟨1, by omega⟩)
      loopless := by
        intro _
        simp [Sym2.mk_isDiag_iff, Fin.ext_iff] }
  else
    ofSimpleGraph (SimpleGraph.cycleGraph L)

private theorem cycleGraph_degree_of_three_le {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

theorem cycleWiring_isRegularOfDegree {L : ℕ} (hL : 2 ≤ L) :
    (cycleWiring L).IsRegularOfDegree 2 := by
  by_cases h2 : L = 2
  · subst h2
    intro v
    dsimp only [cycleWiring]
    rw [dite_eq_left rfl]
    have hv : ∀ e : Fin 2, v ∈ (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin 2)) := by
      intro _
      fin_cases v <;> simp
    let equiv :
        ({ Edge := Fin 2,
           ends := fun _ => s(⟨0, by omega⟩, ⟨1, by omega⟩),
           loopless := by
             intro _
             simp [Sym2.mk_isDiag_iff] } : LooplessMultigraph (Fin 2)).Incidence v ≃
          Fin 2 :=
      Equiv.subtypeUnivEquiv hv
    rw [degree, Fintype.card_congr equiv, Fintype.card_fin]
  · intro v
    rw [cycleWiring, dite_eq_right h2, degree_ofSimpleGraph]
    exact cycleGraph_degree_of_three_le (by omega) v

theorem cycleWiring_connected {L : ℕ} (hL : 2 ≤ L) : (cycleWiring L).Connected := by
  by_cases h2 : L = 2
  · subst h2
    rw [Connected, cycleWiring, dite_eq_left rfl]
    have h01 :
        ({ Edge := Fin 2,
           ends := fun _ => s(⟨0, by omega⟩, ⟨1, by omega⟩),
           loopless := by
             intro _
             simp [Sym2.mk_isDiag_iff] } :
            LooplessMultigraph (Fin 2)).toSimpleGraph.Adj 0 1 :=
      ⟨by decide, (0 : Fin 2), rfl⟩
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact Reachable.rfl
  · rw [cycleWiring, dite_eq_right h2, connected_ofSimpleGraph]
    rw [show L = (L - 1) + 1 by omega]
    exact connected_cycleGraph_add_one

open Classical in
/-- Connected `3`-regular loopless multigraph on even `L ≥ 2` vertices: the `3`-edge dipole for
`L = 2`, `K_4` for `L = 4`, and the prism `C_{L/2} □ K_2` for `L ≥ 6`. -/
noncomputable def cubicWiring (L : ℕ) (hEven : Even L) : LooplessMultigraph (Fin L) :=
  if h2 : L = 2 then
    { Edge := Fin 3
      ends := fun _ => s(⟨0, by omega⟩, ⟨1, by omega⟩)
      loopless := by
        intro _
        simp [Sym2.mk_isDiag_iff, Fin.ext_iff] }
  else if h4 : L = 4 then
    ofSimpleGraph (completeGraph (Fin L))
  else
    let e : Fin (L / 2) × Fin 2 ≃ Fin L :=
      finProdFinEquiv.trans (Fin.castOrderIso (Nat.div_mul_cancel hEven.two_dvd)).toEquiv
    ofSimpleGraph ((SimpleGraph.cycleGraph (L / 2) □ completeGraph (Fin 2)).map e.toEmbedding)

theorem cubicWiring_isRegularOfDegree {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    (cubicWiring L hEven).IsRegularOfDegree 3 := by
  by_cases h2 : L = 2
  · subst h2
    intro v
    dsimp only [cubicWiring]
    rw [dite_eq_left rfl]
    have hv : ∀ e : Fin 3, v ∈ (s(⟨0, by omega⟩, ⟨1, by omega⟩) : Sym2 (Fin 2)) := by
      intro _
      fin_cases v <;> simp
    let equiv :
        ({ Edge := Fin 3,
           ends := fun _ => s(⟨0, by omega⟩, ⟨1, by omega⟩),
           loopless := by
             intro _
             simp [Sym2.mk_isDiag_iff] } : LooplessMultigraph (Fin 2)).Incidence v ≃
          Fin 3 :=
      Equiv.subtypeUnivEquiv hv
    rw [degree, Fintype.card_congr equiv, Fintype.card_fin]
  · by_cases h4 : L = 4
    · subst h4
      intro v
      classical
      rw [cubicWiring, dite_eq_right h2, dite_eq_left rfl, degree_ofSimpleGraph]
      convert SimpleGraph.complete_graph_degree (V := Fin 4) v
      simp
    · intro v
      classical
      rw [cubicWiring, dite_eq_right h2, dite_eq_right h4, degree_ofSimpleGraph]
      let e : Fin (L / 2) × Fin 2 ≃ Fin L :=
        finProdFinEquiv.trans (Fin.castOrderIso (Nat.div_mul_cancel hEven.two_dvd)).toEquiv
      have hmap :
          ((SimpleGraph.cycleGraph (L / 2) □ completeGraph (Fin 2)).map e.toEmbedding).degree v =
            (SimpleGraph.cycleGraph (L / 2) □ completeGraph (Fin 2)).degree (e.symm v) := by
        conv_lhs => rw [← e.apply_symm_apply v]
        convert SimpleGraph.degree_map_apply _ e.toEmbedding (e.symm v)
      rw [hmap, SimpleGraph.degree_boxProd]
      have hcyc : (SimpleGraph.cycleGraph (L / 2)).degree (e.symm v).1 = 2 := by
        have h3 : 3 ≤ L / 2 := by
          obtain ⟨k, rfl⟩ := hEven.two_dvd
          omega
        convert cycleGraph_degree_of_three_le h3 (e.symm v).1
      have hcomp : (completeGraph (Fin 2)).degree (e.symm v).2 = 1 := by
        convert SimpleGraph.complete_graph_degree (V := Fin 2) (e.symm v).2
        simp
      rw [hcyc, hcomp]

theorem cubicWiring_connected {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    (cubicWiring L hEven).Connected := by
  by_cases h2 : L = 2
  · subst h2
    rw [Connected, cubicWiring, dite_eq_left rfl]
    have h01 :
        ({ Edge := Fin 3,
           ends := fun _ => s(⟨0, by omega⟩, ⟨1, by omega⟩),
           loopless := by
             intro _
             simp [Sym2.mk_isDiag_iff] } :
            LooplessMultigraph (Fin 2)).toSimpleGraph.Adj 0 1 :=
      ⟨by decide, (0 : Fin 3), rfl⟩
    refine ⟨fun u v => ?_⟩
    fin_cases u <;> fin_cases v
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h01.symm.reachable
    · exact Reachable.rfl
  · by_cases h4 : L = 4
    · subst h4
      classical
      rw [cubicWiring, dite_eq_right h2, dite_eq_left rfl, connected_ofSimpleGraph]
      exact SimpleGraph.connected_top
    · classical
      rw [cubicWiring, dite_eq_right h2, dite_eq_right h4, connected_ofSimpleGraph]
      let e : Fin (L / 2) × Fin 2 ≃ Fin L :=
        finProdFinEquiv.trans (Fin.castOrderIso (Nat.div_mul_cancel hEven.two_dvd)).toEquiv
      change ((SimpleGraph.cycleGraph (L / 2) □ completeGraph (Fin 2)).map e).Connected
      rw [← (SimpleGraph.Iso.map e
        (SimpleGraph.cycleGraph (L / 2) □ completeGraph (Fin 2))).connected_iff,
        SimpleGraph.connected_boxProd]
      refine ⟨?_, SimpleGraph.connected_top⟩
      have h1 : 1 ≤ L / 2 := by
        obtain ⟨k, rfl⟩ := hEven.two_dvd
        omega
      rw [show L / 2 = (L / 2 - 1) + 1 by omega]
      exact connected_cycleGraph_add_one

end LooplessMultigraph

end SimpleGraph
