module

public import Mathlib

/-! # Shared Challenge Definitions

Definitions shared verbatim between `LinialCounterexamples` and
`palomar/LinialCounterexamples/Challenge.lean` so that every constant in the Challenge
statements matches the Solution's environment identically.
-/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace LinialCounterexamples

/-- A vertex `v` is a leaf of a simple graph `T` if it has a unique neighbor in `T`. -/
def IsLeaf {V : Type*} (T : SimpleGraph V) (v : V) : Prop :=
  ∃! w : V, T.Adj v w

open Classical in
/-- The number of leaves of a finite simple graph `T`. -/
noncomputable def leafCount {V : Type*} [Fintype V] (T : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (IsLeaf T)).card

/-- The maximum number of leaves among all spanning trees of a finite simple graph `G`
(`0` if `G` is not connected). -/
noncomputable def maxLeaves {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ leafCount T = k }

/-- A vertex subset `C : Set V` is a *connected dominating set* of `G` if the induced subgraph
`G[C]` is connected and every vertex of `G` lies in `C` or has a neighbor in `C`. -/
def IsConnectedDominatingSet {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  (G.induce C).Connected ∧ ∀ v : V, v ∈ C ∨ ∃ u ∈ C, G.Adj u v

/-- The connected domination number `γ_c(G)` of a finite simple graph `G`, i.e., the minimum
cardinality of a connected dominating set (`0` if `G` is not connected). -/
noncomputable def connectedDomNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet G C ∧ C.ncard = k }

open Classical in
/-- For integers `n > δ ≥ 3`, `l(n, δ)` (`linialMaxLeaf n δ`) is the largest integer `m` such
that every connected `n`-vertex simple graph of minimum degree at least `δ` has a spanning tree
with at least `m` leaves. -/
noncomputable def linialMaxLeaf (n δ : ℕ) : ℕ :=
  sSup { m : ℕ | ∀ G : SimpleGraph (Fin n), G.Connected → δ ≤ G.minDegree → m ≤ maxLeaves G }

/-- Linial's conjecture at minimum degree `δ`: there is a real constant `c` such that
`l(n, δ) ≥ ((δ - 2) / (δ + 1)) * n + c` for all integers `n > δ`. -/
def LinialConjectureFor (δ : ℕ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, δ < n →
    ((δ : ℝ) - 2) / ((δ : ℝ) + 1) * (n : ℝ) + c ≤ (linialMaxLeaf n δ : ℝ)

/-- The clique-block parameter `w₀(δ) = ⌈(3 + √(4δ + 1)) / 2⌉`. -/
noncomputable def w0 (δ : ℕ) : ℕ :=
  Nat.ceil ((3 + Real.sqrt (4 * (δ : ℝ) + 1)) / 2)

/-- The regular clique-block parameter `w_reg(δ)`: `w₀(δ)` if `δ(δ + w₀(δ))` is even, and
`w₀(δ) + 1` otherwise. -/
noncomputable def wReg (δ : ℕ) : ℕ :=
  if Even (δ * (δ + w0 δ)) then w0 δ else w0 δ + 1

open Classical in
/-- A graph `G` on `L * m` vertices realizes the block parameters `(δ, b, m)` at `L` blocks if
`G` is connected, has minimum degree exactly `δ`, connected domination number `b * L - 2`, and
maximum leaf count `(1 - b / m) * (L * m) + 2`. -/
def RealizesBlockParams (δ b m L : ℕ) (G : SimpleGraph (Fin (L * m))) : Prop :=
  G.Connected ∧
  G.minDegree = δ ∧
  connectedDomNumber G = b * L - 2 ∧
  (maxLeaves G : ℝ) = (1 - (b : ℝ) / (m : ℝ)) * ((L * m : ℕ) : ℝ) + 2

end LinialCounterexamples
-- END SHARED DEFINITIONS
