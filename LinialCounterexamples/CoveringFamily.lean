module

public import LinialCounterexamples.Structural.MissedSet

/-! # Section 4: The covering family

Formalizes balanced complement-free subset multisets (`sec:covering`), the general covering-block
realization theorem (`γ_c(G_T) = 5L - 2` and `δ`-regularity), and the four explicit families of
Table 1 (`tab:matching`) for `δ ∈ {10, 13, 14, 17}`.
-/

@[expose] public section

namespace LinialCounterexamples

open Finset

/-- A family `σ : Fin s → Finset (Fin k)` is *balanced* if each element `t : Fin k` belongs to
exactly `s / 2` members (written `2 * count = s`). -/
def IsBalanced {s k : ℕ} (σ : Fin s → Finset (Fin k)) : Prop :=
  ∀ t : Fin k, 2 * (Finset.univ.filter (fun y : Fin s => t ∈ σ y)).card = s

/-- A family `σ : Fin s → Finset (Fin k)` is *complement-free* if no two members (possibly equal)
are complements in `Fin k`. -/
def IsComplementFree {s k : ℕ} (σ : Fin s → Finset (Fin k)) : Prop :=
  ∀ a b : Fin s, σ a ≠ (σ b)ᶜ

/-- The matching graph `k K_2` on `Fin (2 * k)` joining `2t` and `2t + 1`. -/
def matchingGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj i j := i.1 / 2 = j.1 / 2 ∧ i ≠ j
  symm := ⟨by
    intro i j ⟨hq, hne⟩
    exact ⟨hq.symm, hne.symm⟩⟩
  loopless := ⟨by
    intro i ⟨_, hne⟩
    exact hne rfl⟩

/-- Missed sets `M_{2t} = {y : t ∉ σ y}` and `M_{2t + 1} = {y : t ∈ σ y}` for `Fin (2 * k)`. -/
def coveringMissedSets {s k : ℕ} (σ : Fin s → Finset (Fin k)) (j : Fin (2 * k)) : Finset (Fin s) :=
  let t : Fin k := ⟨j.1 / 2, by omega⟩
  if j.1 % 2 = 0 then Finset.univ.filter (fun y => t ∉ σ y)
  else Finset.univ.filter (fun y => t ∈ σ y)

private def matchingMate {k : ℕ} (j : Fin (2 * k)) : Fin (2 * k) :=
  ⟨2 * (j.1 / 2) + (1 - j.1 % 2), by omega⟩

private lemma matchingGraph_adj_iff {k : ℕ} (j j' : Fin (2 * k)) :
    (matchingGraph k).Adj j j' ↔ j' = matchingMate j := by
  constructor
  · rintro ⟨hq, hne⟩
    have hval : j.1 ≠ j'.1 := fun h => hne (Fin.ext h)
    exact Fin.ext (by dsimp [matchingMate]; omega)
  · rintro rfl
    exact ⟨by dsimp [matchingMate]; omega, Fin.ne_of_val_ne (by dsimp [matchingMate]; omega)⟩

private lemma matchingGraph_degree {k : ℕ} [DecidableRel (matchingGraph k).Adj]
    (j : Fin (2 * k)) :
    (matchingGraph k).degree j = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    show (matchingGraph k).neighborFinset j = {matchingMate j} by
      ext j'; simp [SimpleGraph.mem_neighborFinset, matchingGraph_adj_iff],
    Finset.card_singleton]

private lemma matchingGraph_not_connected {k : ℕ} (hk : 2 ≤ k) :
    ¬ (matchingGraph k).Connected := fun hconn => by
  have hwalk : ∀ {a b : Fin (2 * k)}, (matchingGraph k).Walk a b → a.1 / 2 = b.1 / 2 := by
    intro a b w'; induction w' with
    | nil => rfl
    | cons hadj _ ih => exact hadj.1.trans ih
  have h02 := hwalk (hconn ⟨0, by omega⟩ ⟨2, by omega⟩).some
  dsimp only at h02; omega

private lemma mem_coveringMissedSets {s k : ℕ} (σ : Fin s → Finset (Fin k))
    (j : Fin (2 * k)) (y : Fin s) :
    y ∈ coveringMissedSets σ j ↔
      (if j.1 % 2 = 0 then (⟨j.1 / 2, by omega⟩ : Fin k) ∉ σ y
       else (⟨j.1 / 2, by omega⟩ : Fin k) ∈ σ y) := by
  unfold coveringMissedSets; dsimp only; split_ifs <;> simp

private lemma coveringMissedSets_card {s k r : ℕ} (σ : Fin s → Finset (Fin k))
    (hbal : IsBalanced σ) (hs : 2 * r = s) (j : Fin (2 * k)) :
    (coveringMissedSets σ j).card = r := by
  let t : Fin k := ⟨j.1 / 2, by omega⟩
  have ht := hbal t
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
    (p := fun y : Fin s => t ∈ σ y)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  dsimp only [t] at ht hsum
  unfold coveringMissedSets; dsimp only; split_ifs <;> omega

private lemma coveringMissedSets_missCount {s k : ℕ} (σ : Fin s → Finset (Fin k)) (y : Fin s) :
    missCount (coveringMissedSets σ) y = k := by
  classical
  let f : Fin k → Fin (2 * k) := fun t =>
    if t ∈ σ y then ⟨2 * t.1 + 1, by omega⟩ else ⟨2 * t.1, by omega⟩
  have hf_div (t : Fin k) : (f t).1 / 2 = t.1 := by dsimp [f]; split_ifs <;> dsimp <;> omega
  unfold missCount
  refine (Finset.card_bij (fun (t : Fin k) _ => f t) ?_ ?_ ?_).symm.trans (Finset.card_fin k)
  · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_coveringMissedSets]
    by_cases ht : t ∈ σ y
    · simp only [f, ite_eq_left ht, show ¬ (2 * t.1 + 1) % 2 = 0 by omega, ite_false]
      rwa [show (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin k) = t from Fin.ext (by dsimp; omega)]
    · simp only [f, ite_eq_right ht, show (2 * t.1) % 2 = 0 by omega, ite_true]
      rwa [show (⟨(2 * t.1) / 2, by omega⟩ : Fin k) = t from Fin.ext (by dsimp; omega)]
  · intro t₁ _ t₂ _ heq; exact Fin.ext (by rw [← hf_div t₁, ← hf_div t₂, heq])
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_coveringMissedSets] at hj
    refine ⟨⟨j.1 / 2, by omega⟩, Finset.mem_univ _, ?_⟩
    by_cases hmod : j.1 % 2 = 0
    · simp only [hmod, ite_true] at hj; dsimp [f]; rw [ite_eq_right hj]; exact Fin.ext (by dsimp; omega)
    · simp only [hmod, ite_false] at hj; dsimp [f]; rw [ite_eq_left hj]; exact Fin.ext (by dsimp; omega)

open Classical in
/-- General Section 4 covering construction: for `p ∈ {2, 3}`, `k ≥ 4`, `δ = 4k - p - 4`,
`s = 4k - 2p - 4`, `m = δ + 2k`, any balanced complement-free `σ : Fin s → Finset (Fin k)` and
connected `p`-regular loopless multigraph `T` on `L ≥ 2` vertices yield a `δ`-regular connected
graph on `L * m` vertices with `γ_c = 5L - 2`. -/
theorem coveringFamily_regular {p k L : ℕ} (hp : p = 2 ∨ p = 3) (hk : 4 ≤ k) (hL : 2 ≤ L)
    (σ : Fin (4 * k - 2 * p - 4) → Finset (Fin k)) (hbal : IsBalanced σ)
    (hcf : IsComplementFree σ)
    (T : SimpleGraph.LooplessMultigraph (Fin L)) (hT : T.Connected)
    (hreg : T.IsRegularOfDegree p) :
    ∃ G : SimpleGraph (Fin (L * ((4 * k - p - 4) + 2 * k))),
      RealizesBlockParams (4 * k - p - 4) 5 ((4 * k - p - 4) + 2 * k) L G ∧
      G.IsRegularOfDegree (4 * k - p - 4) := by
  let δ := 4 * k - p - 4
  let σ' : Fin (δ - p) → Finset (Fin k) := fun y => σ ⟨y.1, by omega⟩
  have hbal' : IsBalanced σ' := fun t => by
    have hcard : (Finset.univ.filter fun y : Fin (δ - p) => t ∈ σ' y).card =
        (Finset.univ.filter fun y : Fin (4 * k - 2 * p - 4) => t ∈ σ y).card :=
      Finset.card_bij (fun y _ => ⟨y.1, by omega⟩) (fun _ h => by simpa [σ'] using h)
        (fun _ _ _ _ h => Fin.ext (by exact congrArg (Fin.val : Fin (4 * k - 2 * p - 4) → ℕ) h))
        (fun y hy => ⟨⟨y.1, by omega⟩, by simpa [σ'] using hy, rfl⟩)
    rw [hcard, hbal t]; omega
  have hcf' : IsComplementFree σ' := fun a b => hcf ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
  have h2r : 2 * (2 * k - p - 2) = δ - p := by omega
  let H := matchingGraph k
  let M := coveringMissedSets σ'
  have hM_card' (j : Fin (2 * k)) : (M j).card = 2 * k - p - 2 :=
    coveringMissedSets_card σ' hbal' h2r j
  have hM_strict (j : Fin (2 * k)) : M j ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
      have := congrArg Finset.card heq
      rw [hM_card' j, Finset.card_univ, Fintype.card_fin] at this; omega⟩
  have hM_card (j : Fin (2 * k)) : (M j).card + p + H.degree j = 2 * k - 1 := by
    rw [hM_card' j, matchingGraph_degree j]; omega
  have hmc (y : Fin (δ - p)) : missCount M y = k := coveringMissedSets_missCount σ' y
  have hpar : Even (((δ - p : ℕ) : ℤ) * (((δ - p : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ)) +
      ∑ j : Fin (2 * k), ((M j).card : ℤ)) := by
    let q : ℤ := ((2 * k - p - 2 : ℕ) : ℤ)
    have hsum : ∑ j : Fin (2 * k), ((M j).card : ℤ) = ((2 * k : ℕ) : ℤ) * q := by
      simp_rw [hM_card', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    rw [hsum, show ((δ - p : ℕ) : ℤ) = 2 * q by dsimp [q, δ]; omega]
    exact ⟨q * (2 * q - (k : ℤ)), by push_cast; ring⟩
  obtain ⟨assign⟩ := exists_portalAssign (P := Fin p) (by simpa using hreg)
  obtain ⟨G_S, hG₀_reg⟩ := prop4_missed_regular (by omega : 1 ≤ p) (by omega : p < δ)
    (by omega : 2 ≤ 2 * k) H M hM_strict hM_card (fun y => by rw [hmc y]; omega)
    (by simpa using hL) hT hreg assign (fun y₁ y₂ => by rw [hmc y₁, hmc y₂]; omega)
    (fun y => by rw [hmc y]; omega) hpar
  let B := missedSetBlock (by omega : 1 ≤ p) (by omega : p < δ) (by omega : 2 ≤ 2 * k)
    H M hM_strict G_S
  let G₀ := wiredGraph B T assign
  have hC1 (a b : Fin (δ - p)) : ∃ j : Fin (2 * k), a ∈ M j ∧ b ∈ M j := by
    obtain ⟨t, ht⟩ : ∃ t : Fin k, (t ∈ σ' a ∧ t ∈ σ' b) ∨ (t ∉ σ' a ∧ t ∉ σ' b) := by
      by_contra! hnone; exact hcf' a b (by ext t; rw [Finset.mem_compl]; have := hnone t; tauto)
    rcases ht with hmem | hnmem
    · refine ⟨⟨2 * t.1 + 1, by omega⟩, ?_⟩
      simp only [M, mem_coveringMissedSets, show ¬ (2 * t.1 + 1) % 2 = 0 by omega, ite_false]
      rw [show (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin k) = t from Fin.ext (by dsimp; omega)]; exact hmem
    · refine ⟨⟨2 * t.1, by omega⟩, ?_⟩
      simp only [M, mem_coveringMissedSets, show (2 * t.1) % 2 = 0 by omega, ite_true]
      rw [show (⟨(2 * t.1) / 2, by omega⟩ : Fin k) = t from Fin.ext (by dsimp; omega)]; exact hnmem
  have hC2 (j : Fin (2 * k)) (y : Fin (δ - p)) :
      y ∈ M j ∨ ∃ t : Fin (2 * k), H.Adj j t ∧ y ∈ M t := by
    by_cases hy : y ∈ M j; · exact Or.inl hy
    refine Or.inr ⟨matchingMate j, (matchingGraph_adj_iff j _).mpr rfl, ?_⟩
    simp only [M, mem_coveringMissedSets] at hy ⊢
    have hdiv : (⟨(matchingMate j).1 / 2, by omega⟩ : Fin k) = ⟨j.1 / 2, by omega⟩ :=
      Fin.ext (by dsimp [matchingMate]; omega)
    by_cases hj : j.1 % 2 = 0
    · simp only [hj, ite_true, show ¬ (matchingMate j).1 % 2 = 0 by dsimp [matchingMate]; omega,
        ite_false, hdiv] at hy ⊢; exact not_not.mp hy
    · simp only [hj, ite_false, show (matchingMate j).1 % 2 = 0 by dsimp [matchingMate]; omega,
        ite_true, hdiv] at hy ⊢; exact hy
  have hG₀_cd : connectedDomNumber G₀ = 5 * L - 2 := by
    simpa using prop4_missed_covering (by omega : 1 ≤ p) (by omega : p < δ) (by omega : 2 ≤ 2 * k)
      H M hM_strict (by simpa using hL) hT hreg assign G_S (matchingGraph_not_connected (by omega))
      hC1 hC2
  have hm : Fintype.card (Fin p) + Fintype.card (Fin (δ - p)) + Fintype.card (Fin (2 * k)) =
      δ + 2 * k := by simp only [Fintype.card_fin]; omega
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  have hG_reg : G.IsRegularOfDegree δ := isRegularOfDegree_of_iso e.symm hG₀_reg
  have : Nonempty (Fin (L * (δ + 2 * k))) := ⟨⟨0, by nlinarith⟩⟩
  have hG_min : G₀.minDegree = δ := by
    have : Nonempty (Fin L × (Fin p ⊕ Fin (δ - p) ⊕ Fin (2 * k))) :=
      ⟨(⟨0, by omega⟩, .inl ⟨0, by omega⟩)⟩
    exact minDegree_eq_of_isRegularOfDegree hG₀_reg
  exact ⟨G, realizesBlockParams_of_iso (by omega) (by omega) hL (by omega) e.symm
    (wiredGraph_connected B hT assign) hG_min hG₀_cd, hG_reg⟩

/-! ## Table 1 (`tab:matching`) explicit families -/

/-- Table 1 multiset for `δ = 10` (`p = 2, k = 4, s = 8, m = 18`). -/
def sigma10 : Fin 8 → Finset (Fin 4)
  | 0 => ∅
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {1, 2}
  | 4 => {3}
  | 5 => {0, 1, 3}
  | 6 => {0, 2, 3}
  | 7 => {1, 2, 3}

/-- Table 1 multiset for `δ = 13` (`p = 3, k = 5, s = 10, m = 23`), translates mod `5` of
`{0, 1, 2}` and `{0, 2}`. -/
def sigma13 : Fin 10 → Finset (Fin 5)
  | ⟨i, hi⟩ =>
    if h : i < 5 then
      let sh : Fin 5 := ⟨i, h⟩
      {sh, sh + 1, sh + 2}
    else
      let sh : Fin 5 := ⟨i - 5, by omega⟩
      {sh, sh + 2}

/-- Table 1 multiset for `δ = 14` (`p = 2, k = 5, s = 12, m = 24`), translates mod `5` of
`{0, 1, 2, 3}` and `{0, 1}` together with two copies of `∅`. -/
def sigma14 : Fin 12 → Finset (Fin 5)
  | ⟨i, hi⟩ =>
    if h1 : i < 5 then
      let sh : Fin 5 := ⟨i, h1⟩
      {sh, sh + 1, sh + 2, sh + 3}
    else if h2 : i < 10 then
      let sh : Fin 5 := ⟨i - 5, by omega⟩
      {sh, sh + 1}
    else
      ∅

/-- Table 1 multiset for `δ = 17` (`p = 3, k = 6, s = 14, m = 29`), translates mod `6` of
`{0, 1, 2, 3}` and `{0}` together with two copies of `Finset.univ`. -/
def sigma17 : Fin 14 → Finset (Fin 6)
  | ⟨i, hi⟩ =>
    if h1 : i < 6 then
      let sh : Fin 6 := ⟨i, h1⟩
      {sh, sh + 1, sh + 2, sh + 3}
    else if h2 : i < 12 then
      let sh : Fin 6 := ⟨i - 6, by omega⟩
      {sh}
    else
      Finset.univ

theorem sigma10_valid : IsBalanced sigma10 ∧ IsComplementFree sigma10 := by
  unfold IsBalanced IsComplementFree
  decide
theorem sigma13_valid : IsBalanced sigma13 ∧ IsComplementFree sigma13 := by
  unfold IsBalanced IsComplementFree
  decide
theorem sigma14_valid : IsBalanced sigma14 ∧ IsComplementFree sigma14 := by
  unfold IsBalanced IsComplementFree
  decide
theorem sigma17_valid : IsBalanced sigma17 ∧ IsComplementFree sigma17 := by
  unfold IsBalanced IsComplementFree
  decide

open Classical in
theorem degree10_regular {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * 18)),
      RealizesBlockParams 10 5 18 L G ∧ G.IsRegularOfDegree 10 :=
  coveringFamily_regular (p := 2) (k := 4) (Or.inl rfl) (by omega) hL sigma10
    sigma10_valid.1 sigma10_valid.2 (SimpleGraph.LooplessMultigraph.cycleWiring L)
    (SimpleGraph.LooplessMultigraph.cycleWiring_connected hL)
    (SimpleGraph.LooplessMultigraph.cycleWiring_isRegularOfDegree hL)

open Classical in
theorem degree13_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 13 5 23 L G ∧ G.IsRegularOfDegree 13 :=
  coveringFamily_regular (p := 3) (k := 5) (Or.inr rfl) (by omega) hL sigma13
    sigma13_valid.1 sigma13_valid.2 (SimpleGraph.LooplessMultigraph.cubicWiring L hEven)
    (SimpleGraph.LooplessMultigraph.cubicWiring_connected hL hEven)
    (SimpleGraph.LooplessMultigraph.cubicWiring_isRegularOfDegree hL hEven)

open Classical in
theorem degree14_regular {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * 24)),
      RealizesBlockParams 14 5 24 L G ∧ G.IsRegularOfDegree 14 :=
  coveringFamily_regular (p := 2) (k := 5) (Or.inl rfl) (by omega) hL sigma14
    sigma14_valid.1 sigma14_valid.2 (SimpleGraph.LooplessMultigraph.cycleWiring L)
    (SimpleGraph.LooplessMultigraph.cycleWiring_connected hL)
    (SimpleGraph.LooplessMultigraph.cycleWiring_isRegularOfDegree hL)

open Classical in
theorem degree17_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 29)),
      RealizesBlockParams 17 5 29 L G ∧ G.IsRegularOfDegree 17 :=
  coveringFamily_regular (p := 3) (k := 6) (Or.inr rfl) (by omega) hL sigma17
    sigma17_valid.1 sigma17_valid.2 (SimpleGraph.LooplessMultigraph.cubicWiring L hEven)
    (SimpleGraph.LooplessMultigraph.cubicWiring_connected hL hEven)
    (SimpleGraph.LooplessMultigraph.cubicWiring_isRegularOfDegree hL hEven)

end LinialCounterexamples
