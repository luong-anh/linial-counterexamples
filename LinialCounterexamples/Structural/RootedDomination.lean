module

public import LinialCounterexamples.Introduction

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
  have hne : { k : ℕ | ∃ C : Set V, IsConnectedDominatingSet H C ∧ a ∈ C ∧ C.ncard = k }.Nonempty :=
    ⟨Set.univ.ncard, Set.univ,
      ⟨H.induceUnivIso.connected_iff.mpr hH, fun v => Or.inl (Set.mem_univ v)⟩,
      Set.mem_univ a, rfl⟩
  exact Nat.sInf_mem hne

theorem rootedConnectedDomNumber_le_ncard {V : Type*} [Finite V] {H : SimpleGraph V} {a : V}
    {C : Set V} (hC : IsConnectedDominatingSet H C) (ha : a ∈ C) :
    rootedConnectedDomNumber H a ≤ C.ncard :=
  Nat.sInf_le ⟨C, hC, ha, rfl⟩

theorem one_le_rootedConnectedDomNumber {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.Connected) (a : V) :
    1 ≤ rootedConnectedDomNumber H a := by
  obtain ⟨C, _, ha, hcard⟩ := exists_min_rooted_cds hH a
  exact hcard ▸ Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem ha)

theorem connectedDomNumber_le_rootedConnectedDomNumber {V : Type*} [Finite V]
    {H : SimpleGraph V} (hH : H.Connected) (a : V) :
    connectedDomNumber H ≤ rootedConnectedDomNumber H a := by
  obtain ⟨C, hC, _, hcard⟩ := exists_min_rooted_cds hH a
  exact hcard ▸ Nat.sInf_le ⟨C, hC, rfl⟩

theorem rootedConnectedDomNumber_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) (a : V) :
    rootedConnectedDomNumber H₁ a = rootedConnectedDomNumber H₂ (e a) :=
  congrArg sInf <| Set.ext fun _ =>
    ⟨fun ⟨C, hC, ha, h⟩ => ⟨e '' C, (isConnectedDominatingSet_iff_of_iso e C).mp hC,
        Set.mem_image_of_mem e ha, h ▸ Set.ncard_image_of_injective C e.injective⟩,
     fun ⟨C', hC', ha', h⟩ => ⟨e.symm '' C', (isConnectedDominatingSet_iff_of_iso e.symm C').mp hC',
        e.symm_apply_apply a ▸ Set.mem_image_of_mem e.symm ha',
        h ▸ Set.ncard_image_of_injective C' e.symm.injective⟩⟩

end LinialCounterexamples
