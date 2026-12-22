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

theorem otherEnd_ne [DecidableEq V] {v : V} (inc : T.Incidence v) : T.otherEnd inc ≠ v := by
  sorry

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
  sorry

theorem connected_ofSimpleGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (ofSimpleGraph G).Connected ↔ G.Connected := by
  sorry

/-- The `p`-edge dipole on two vertices. -/
def dipole (p : ℕ) : LooplessMultigraph (Fin 2) where
  Edge := Fin p
  ends _ := s(0, 1)
  loopless _ := by simp [Sym2.mk_isDiag_iff]

theorem dipole_isRegularOfDegree (p : ℕ) : (dipole p).IsRegularOfDegree p := by
  sorry

theorem dipole_connected {p : ℕ} (hp : 1 ≤ p) : (dipole p).Connected := by
  sorry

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

theorem cycleWiring_isRegularOfDegree {L : ℕ} (hL : 2 ≤ L) :
    (cycleWiring L).IsRegularOfDegree 2 := by
  sorry

theorem cycleWiring_connected {L : ℕ} (hL : 2 ≤ L) : (cycleWiring L).Connected := by
  sorry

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
  sorry

theorem cubicWiring_connected {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    (cubicWiring L hEven).Connected := by
  sorry

end LooplessMultigraph

end SimpleGraph
