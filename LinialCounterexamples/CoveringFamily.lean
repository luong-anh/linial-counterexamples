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
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnf : (matchingGraph k).neighborFinset j = {matchingMate j} := by
    ext j'
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact matchingGraph_adj_iff j j'
  rw [hnf, Finset.card_singleton]

private lemma matchingGraph_not_connected {k : ℕ} (hk : 2 ≤ k) :
    ¬ (matchingGraph k).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨2, by omega⟩
  have hwalk : ∀ {a b : Fin (2 * k)}, (matchingGraph k).Walk a b → a.1 / 2 = b.1 / 2 := by
    intro a b w'
    induction w' with
    | nil => rfl
    | cons hadj _ ih => exact hadj.1.trans ih
  have h02 := hwalk w
  dsimp only at h02
  omega

private lemma mem_coveringMissedSets_even {s k : ℕ} (σ : Fin s → Finset (Fin k))
    (j : Fin (2 * k)) (hj : j.1 % 2 = 0) (y : Fin s) :
    y ∈ coveringMissedSets σ j ↔ (⟨j.1 / 2, by omega⟩ : Fin k) ∉ σ y := by
  unfold coveringMissedSets
  dsimp only
  rw [ite_eq_left hj, Finset.mem_filter]
  simp

private lemma mem_coveringMissedSets_odd {s k : ℕ} (σ : Fin s → Finset (Fin k))
    (j : Fin (2 * k)) (hj : j.1 % 2 ≠ 0) (y : Fin s) :
    y ∈ coveringMissedSets σ j ↔ (⟨j.1 / 2, by omega⟩ : Fin k) ∈ σ y := by
  unfold coveringMissedSets
  dsimp only
  rw [ite_eq_right hj, Finset.mem_filter]
  simp

private lemma mem_coveringMissedSets_two_mul {s k : ℕ} (σ : Fin s → Finset (Fin k))
    (t : Fin k) (y : Fin s) :
    y ∈ coveringMissedSets σ ⟨2 * t.1, by omega⟩ ↔ t ∉ σ y := by
  rw [mem_coveringMissedSets_even σ _ (by dsimp; omega)]
  have ht : (⟨(⟨2 * t.1, by omega⟩ : Fin (2 * k)).1 / 2, by omega⟩ : Fin k) = t :=
    Fin.ext (by dsimp; omega)
  rw [ht]

private lemma mem_coveringMissedSets_two_mul_add_one {s k : ℕ} (σ : Fin s → Finset (Fin k))
    (t : Fin k) (y : Fin s) :
    y ∈ coveringMissedSets σ ⟨2 * t.1 + 1, by omega⟩ ↔ t ∈ σ y := by
  rw [mem_coveringMissedSets_odd σ _ (by dsimp; omega)]
  have ht : (⟨(⟨2 * t.1 + 1, by omega⟩ : Fin (2 * k)).1 / 2, by omega⟩ : Fin k) = t :=
    Fin.ext (by dsimp; omega)
  rw [ht]

private lemma coveringMissedSets_card {s k r : ℕ} (σ : Fin s → Finset (Fin k))
    (hbal : IsBalanced σ) (hs : 2 * r = s) (j : Fin (2 * k)) :
    (coveringMissedSets σ j).card = r := by
  let t : Fin k := ⟨j.1 / 2, by omega⟩
  have ht := hbal t
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
    (p := fun y : Fin s => t ∈ σ y)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  dsimp only [t] at ht hsum
  unfold coveringMissedSets
  dsimp only
  split_ifs <;> omega

private lemma coveringMissedSets_missCount {s k : ℕ} (σ : Fin s → Finset (Fin k)) (y : Fin s) :
    missCount (coveringMissedSets σ) y = k := by
  classical
  let f : Fin k → Fin (2 * k) := fun t =>
    if t ∈ σ y then ⟨2 * t.1 + 1, by omega⟩ else ⟨2 * t.1, by omega⟩
  have hf_div : ∀ t : Fin k, (f t).1 / 2 = t.1 := fun t => by
    dsimp only [f]
    split_ifs <;> dsimp <;> omega
  unfold missCount
  refine (Finset.card_bij (fun (t : Fin k) _ => f t) ?_ ?_ ?_).symm.trans (Finset.card_fin k)
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : t ∈ σ y
    · have hf : f t = ⟨2 * t.1 + 1, by omega⟩ := ite_eq_left ht
      rw [hf, mem_coveringMissedSets_two_mul_add_one]
      exact ht
    · have hf : f t = ⟨2 * t.1, by omega⟩ := ite_eq_right ht
      rw [hf, mem_coveringMissedSets_two_mul]
      exact ht
  · intro t₁ _ t₂ _ heq
    exact Fin.ext (by rw [← hf_div t₁, ← hf_div t₂, heq])
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let t : Fin k := ⟨j.1 / 2, by omega⟩
    refine ⟨t, Finset.mem_univ _, ?_⟩
    by_cases hmod : j.1 % 2 = 0
    · rw [mem_coveringMissedSets_even σ j hmod] at hj
      dsimp only [f]
      rw [ite_eq_right hj]
      exact Fin.ext (by dsimp [t]; omega)
    · rw [mem_coveringMissedSets_odd σ j hmod] at hj
      dsimp only [f]
      rw [ite_eq_left hj]
      exact Fin.ext (by dsimp [t]; omega)

private lemma iso_degree_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (v : V₁) :
    G₁.degree v = G₂.degree (e v) := by
  let f : G₁.neighborFinset v ≃ G₂.neighborFinset (e v) :=
    { toFun := fun ⟨u, hu⟩ =>
        ⟨e u, (G₂.mem_neighborFinset _ _).mpr (e.map_adj_iff.mpr ((G₁.mem_neighborFinset _ _).mp hu))⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨e.symm w, (G₁.mem_neighborFinset _ _).mpr (e.map_adj_iff.mp (by
          simpa using (G₂.mem_neighborFinset _ _).mp hw))⟩
      left_inv := fun ⟨u, _⟩ => Subtype.ext (e.symm_apply_apply u)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }
  rw [← G₁.card_neighborFinset_eq_degree, ← Fintype.card_coe (G₁.neighborFinset v),
    Fintype.card_congr f, Fintype.card_coe, G₂.card_neighborFinset_eq_degree]

private lemma minDegree_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℕ} (hreg : G.IsRegularOfDegree δ) :
    G.minDegree = δ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact le_antisymm ((G.minDegree_le_degree v₀).trans_eq (hreg v₀))
    (SimpleGraph.le_minDegree_of_forall_le_degree G δ fun v => (hreg v).ge)

open Classical in
private lemma coveringFamily_regular_aux {p k L δ s : ℕ} (hp : p = 2 ∨ p = 3) (hk : 4 ≤ k)
    (hL : 2 ≤ L) (hδ : δ = 4 * k - p - 4) (hs : s = δ - p)
    (σ : Fin s → Finset (Fin k)) (hbal : IsBalanced σ) (hcf : IsComplementFree σ)
    (T : SimpleGraph.LooplessMultigraph (Fin L)) (hT : T.Connected)
    (hreg : T.IsRegularOfDegree p) :
    ∃ G : SimpleGraph (Fin (L * (δ + 2 * k))),
      RealizesBlockParams δ 5 (δ + 2 * k) L G ∧ G.IsRegularOfDegree δ := by
  subst hs
  have h2r : 2 * (2 * k - p - 2) = δ - p := by omega
  let H := matchingGraph k
  let M := coveringMissedSets σ
  have hM_strict : ∀ j : Fin (2 * k), M j ⊂ Finset.univ := by
    intro j
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hcard := congrArg Finset.card heq
    rw [coveringMissedSets_card σ hbal h2r j, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hM_card : ∀ j : Fin (2 * k), (M j).card + p + H.degree j = 2 * k - 1 := by
    intro j
    rw [coveringMissedSets_card σ hbal h2r j, matchingGraph_degree j]
    omega
  have hc_upper : ∀ y : Fin (δ - p), missCount M y ≤ 2 * k - 1 := fun y => by
    rw [coveringMissedSets_missCount σ y]
    omega
  have hc_diff : ∀ y₁ y₂ : Fin (δ - p), missCount M y₁ ≤ missCount M y₂ + 1 := fun y₁ y₂ => by
    rw [coveringMissedSets_missCount σ y₁, coveringMissedSets_missCount σ y₂]
    omega
  have hc_lower : ∀ y : Fin (δ - p),
      ((2 * k : ℕ) : ℤ) - ((δ - p : ℕ) : ℤ) ≤ (missCount M y : ℤ) := fun y => by
    rw [coveringMissedSets_missCount σ y]
    omega
  have hpar : Even (((δ - p : ℕ) : ℤ) * (((δ - p : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ)) +
      ∑ j : Fin (2 * k), ((M j).card : ℤ)) := by
    have hsum : ∑ j : Fin (2 * k), ((M j).card : ℤ) =
        ((2 * k : ℕ) : ℤ) * ((2 * k - p - 2 : ℕ) : ℤ) := by
      have hcard : ∀ j : Fin (2 * k), ((M j).card : ℤ) = ((2 * k - p - 2 : ℕ) : ℤ) := fun j => by
        rw [coveringMissedSets_card σ hbal h2r j]
      simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    let q : ℤ := ((2 * k - p - 2 : ℕ) : ℤ)
    have hs2 : ((δ - p : ℕ) : ℤ) = 2 * q := by
      dsimp [q]
      omega
    refine ⟨q * (2 * q - (k : ℤ)), ?_⟩
    rw [hs2]
    push_cast
    ring
  obtain ⟨assign⟩ := exists_portalAssign (P := Fin p) (by simpa using hreg)
  obtain ⟨G_S, hG₀_reg⟩ := prop4_missed_regular (by omega : 1 ≤ p) (by omega : p < δ)
    (by omega : 2 ≤ 2 * k) H M hM_strict hM_card hc_upper (by simpa using hL) hT hreg assign
    hc_diff hc_lower hpar
  let B := missedSetBlock (by omega : 1 ≤ p) (by omega : p < δ) (by omega : 2 ≤ 2 * k)
    H M hM_strict G_S
  let G₀ := wiredGraph B T assign
  have hG₀_conn : G₀.Connected := wiredGraph_connected B hT assign
  have hC1 : ∀ a b : Fin (δ - p), ∃ j : Fin (2 * k), a ∈ M j ∧ b ∈ M j := by
    intro a b
    have hex : ∃ t : Fin k, (t ∈ σ a ∧ t ∈ σ b) ∨ (t ∉ σ a ∧ t ∉ σ b) := by
      by_contra! hnone
      apply hcf a b
      ext t
      rw [Finset.mem_compl]
      have h1 := (hnone t).1
      have h2 := (hnone t).2
      tauto
    obtain ⟨t, hmem | hnmem⟩ := hex
    · refine ⟨⟨2 * t.1 + 1, by omega⟩, ?_⟩
      dsimp [M]
      simp only [mem_coveringMissedSets_two_mul_add_one]
      exact hmem
    · refine ⟨⟨2 * t.1, by omega⟩, ?_⟩
      dsimp [M]
      simp only [mem_coveringMissedSets_two_mul]
      exact hnmem
  have hC2 : ∀ j : Fin (2 * k), ∀ y : Fin (δ - p),
      y ∈ M j ∨ ∃ t : Fin (2 * k), H.Adj j t ∧ y ∈ M t := by
    intro j y
    by_cases hy : y ∈ M j
    · exact Or.inl hy
    · refine Or.inr ⟨matchingMate j, (matchingGraph_adj_iff j (matchingMate j)).mpr rfl, ?_⟩
      dsimp [M] at hy ⊢
      have hdiv : (⟨(matchingMate j).1 / 2, by omega⟩ : Fin k) = ⟨j.1 / 2, by omega⟩ :=
        Fin.ext (by dsimp [matchingMate]; omega)
      by_cases hj : j.1 % 2 = 0
      · rw [mem_coveringMissedSets_even σ j hj] at hy
        rw [mem_coveringMissedSets_odd σ (matchingMate j) (by dsimp [matchingMate]; omega), hdiv]
        exact not_not.mp hy
      · rw [mem_coveringMissedSets_odd σ j hj] at hy
        rw [mem_coveringMissedSets_even σ (matchingMate j) (by dsimp [matchingMate]; omega), hdiv]
        exact hy
  have hG₀_cd : connectedDomNumber G₀ = 5 * L - 2 := by
    have hcd := prop4_missed_covering (by omega : 1 ≤ p) (by omega : p < δ) (by omega : 2 ≤ 2 * k)
      H M hM_strict (by simpa using hL) hT hreg assign G_S (matchingGraph_not_connected (by omega))
      hC1 hC2
    simpa using hcd
  have hm : Fintype.card (Fin p) + Fintype.card (Fin (δ - p)) + Fintype.card (Fin (2 * k)) =
      δ + 2 * k := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  have hG_conn : G.Connected := e.connected_iff.mpr hG₀_conn
  have hG_reg : G.IsRegularOfDegree δ := fun v => (iso_degree_eq e v).trans (hG₀_reg (e v))
  have h5L : 5 * L ≤ L * (δ + 2 * k) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left L (by omega : 5 ≤ δ + 2 * k)
  have : Nonempty (Fin (L * (δ + 2 * k))) := ⟨⟨0, by omega⟩⟩
  have hG_min : G.minDegree = δ := minDegree_eq_of_isRegularOfDegree hG_reg
  have hG_cd : connectedDomNumber G = 5 * L - 2 :=
    (connectedDomNumber_eq_of_iso e).trans hG₀_cd
  have hG_max : (maxLeaves G : ℝ) =
      (1 - (5 : ℝ) / ((δ + 2 * k : ℕ) : ℝ)) * ((L * (δ + 2 * k) : ℕ) : ℝ) + 2 := by
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by rw [Fintype.card_fin]; omega) hG_conn
    rw [Fintype.card_fin, hG_cd] at hmax
    have hle1 : 5 * L - 2 ≤ L * (δ + 2 * k) := by omega
    have hle2 : 2 ≤ 5 * L := by omega
    rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    have hpos : ((δ : ℝ) + 2 * (k : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨G, ⟨hG_conn, hG_min, hG_cd, hG_max⟩, hG_reg⟩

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
      G.IsRegularOfDegree (4 * k - p - 4) :=
  coveringFamily_regular_aux hp hk hL rfl (by omega) σ hbal hcf T hT hreg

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
