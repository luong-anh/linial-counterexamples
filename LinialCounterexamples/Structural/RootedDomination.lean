module

public import LinialCounterexamples.Defs

/-! # Rooted connected domination

Defines the rooted connected domination number `γ_c(H; a)` (`rootedConnectedDomNumber`) for a
finite simple graph `H` and root vertex `a`, along with its basic properties.
-/

@[expose] public section

namespace LinialCounterexamples

/-- The rooted connected domination number `γ_c(H; a)` is the minimum cardinality of a
connected dominating set of `H` that contains the root `a` (`0` if none exists). -/
noncomputable def rootedConnectedDomNumber {V : Type*} [Finite V] (H : SimpleGraph V)
    (a : V) : ℕ :=
  sInf { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet H C ∧ a ∈ C ∧ C.ncard = k }

theorem exists_min_rooted_cds {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (a : V) :
    ∃ C : Set V, IsConnectedDominatingSet H C ∧ a ∈ C ∧ C.ncard = rootedConnectedDomNumber H a := by
  sorry

theorem rootedConnectedDomNumber_le_ncard {V : Type*} [Finite V] {H : SimpleGraph V} {a : V}
    {C : Set V} (hC : IsConnectedDominatingSet H C) (ha : a ∈ C) :
    rootedConnectedDomNumber H a ≤ C.ncard := by
  sorry

theorem one_le_rootedConnectedDomNumber {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (a : V) :
    1 ≤ rootedConnectedDomNumber H a := by
  sorry

theorem connectedDomNumber_le_rootedConnectedDomNumber {V : Type*} [Finite V]
    {H : SimpleGraph V} (hH : H.Connected) (a : V) :
    connectedDomNumber H ≤ rootedConnectedDomNumber H a := by
  sorry

theorem rootedConnectedDomNumber_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) (a : V) :
    rootedConnectedDomNumber H₁ a = rootedConnectedDomNumber H₂ (e a) := by
  sorry

end LinialCounterexamples
