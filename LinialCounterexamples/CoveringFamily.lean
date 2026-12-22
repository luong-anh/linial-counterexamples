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
  sorry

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

theorem sigma10_valid : IsBalanced sigma10 ∧ IsComplementFree sigma10 := by sorry
theorem sigma13_valid : IsBalanced sigma13 ∧ IsComplementFree sigma13 := by sorry
theorem sigma14_valid : IsBalanced sigma14 ∧ IsComplementFree sigma14 := by sorry
theorem sigma17_valid : IsBalanced sigma17 ∧ IsComplementFree sigma17 := by sorry

open Classical in
theorem degree10_regular {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * 18)),
      RealizesBlockParams 10 5 18 L G ∧ G.IsRegularOfDegree 10 := by
  sorry

open Classical in
theorem degree13_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 13 5 23 L G ∧ G.IsRegularOfDegree 13 := by
  sorry

open Classical in
theorem degree14_regular {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * 24)),
      RealizesBlockParams 14 5 24 L G ∧ G.IsRegularOfDegree 14 := by
  sorry

open Classical in
theorem degree17_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 29)),
      RealizesBlockParams 17 5 29 L G ∧ G.IsRegularOfDegree 17 := by
  sorry

end LinialCounterexamples
