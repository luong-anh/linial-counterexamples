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

private lemma isConnectedDominatingSet_image {V W : Type*} {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) {C : Set V}
    (hC : IsConnectedDominatingSet H₁ C) :
    IsConnectedDominatingSet H₂ (e '' C) := by
  refine ⟨?_, fun w => ?_⟩
  · have hbij : Set.BijOn e C (e '' C) :=
      ⟨Set.mapsTo_image e C, e.injective.injOn, Set.surjOn_image e C⟩
    exact (e.induce hbij).connected_iff.mp hC.1
  · rcases hC.2 (e.symm w) with hv | ⟨u, hu, hadj⟩
    · exact Or.inl ⟨e.symm w, hv, e.apply_symm_apply w⟩
    · exact Or.inr ⟨e u, Set.mem_image_of_mem e hu, by rw [← e.apply_symm_apply w, e.map_adj_iff]; exact hadj⟩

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
  rw [← hcard]
  exact Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem ha)

theorem connectedDomNumber_le_rootedConnectedDomNumber {V : Type*} [Finite V]
    {H : SimpleGraph V} (hH : H.Connected) (a : V) :
    connectedDomNumber H ≤ rootedConnectedDomNumber H a := by
  obtain ⟨C, hC, _, hcard⟩ := exists_min_rooted_cds hH a
  rw [← hcard]
  exact Nat.sInf_le ⟨C, hC, rfl⟩

theorem rootedConnectedDomNumber_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) (a : V) :
    rootedConnectedDomNumber H₁ a = rootedConnectedDomNumber H₂ (e a) := by
  refine congrArg sInf (Set.ext fun k => ⟨?_, ?_⟩)
  · rintro ⟨C, hC, ha, rfl⟩
    exact ⟨e '' C, isConnectedDominatingSet_image e hC, Set.mem_image_of_mem e ha,
      Set.ncard_image_of_injective C e.injective⟩
  · rintro ⟨C', hC', ha', rfl⟩
    exact ⟨e.symm '' C', isConnectedDominatingSet_image e.symm hC',
      e.symm_apply_apply a ▸ Set.mem_image_of_mem e.symm ha',
      Set.ncard_image_of_injective C' e.symm.injective⟩

end LinialCounterexamples
