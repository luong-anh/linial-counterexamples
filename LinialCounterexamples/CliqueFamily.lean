module

public import LinialCounterexamples.Structural.MissedSet

/-! # Section 3: The clique-block family

Formalizes the clique-block constructions (`sec:clique`): characterization of `w₀(δ)`,
inequality `(1)` (`eq:strict`), cyclic-interval missed sets for `δ ∈ {12, 16} ∪ [18, ∞)`
(both `w₀` and `w_reg` regular realizations), and the three-portal clique block for `δ = 15`.
-/

@[expose] public section

namespace LinialCounterexamples

private lemma w0_mem_iff {δ : ℕ} (hδ : 9 ≤ δ) (w : ℕ) :
    (4 ≤ w ∧ δ - 2 ≤ w * (w - 3)) ↔
      (3 + Real.sqrt (4 * (δ : ℝ) + 1)) / 2 ≤ (w : ℝ) := by
  constructor
  · rintro ⟨hw4, hmul⟩
    have hmul_r : ((δ - 2 : ℕ) : ℝ) ≤ ((w * (w - 3) : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)] at hmul_r
    norm_num at hmul_r
    have hsq : 4 * (δ : ℝ) + 1 ≤ (2 * (w : ℝ) - 3) ^ 2 := by
      nlinarith
    have hsqrt : Real.sqrt (4 * (δ : ℝ) + 1) ≤ 2 * (w : ℝ) - 3 :=
      Real.sqrt_le_iff.mpr ⟨by
        have : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw4
        linarith, hsq⟩
    linarith
  · intro hle
    have hgt36 : (6 : ℝ) ^ 2 < 4 * (δ : ℝ) + 1 := by
      have hδr : (9 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
      linarith
    have hsqrt6 : (6 : ℝ) < Real.sqrt (4 * (δ : ℝ) + 1) :=
      Real.lt_sqrt_of_sq_lt hgt36
    have hw_gt : (4.5 : ℝ) < (w : ℝ) := by linarith
    have hw4 : 4 ≤ w := by
      have : (4 : ℝ) < (w : ℝ) := by linarith
      have : 4 < w := by exact_mod_cast this
      omega
    have hsqrt_le : Real.sqrt (4 * (δ : ℝ) + 1) ≤ 2 * (w : ℝ) - 3 := by linarith
    have hsq : 4 * (δ : ℝ) + 1 ≤ (2 * (w : ℝ) - 3) ^ 2 := by
      have h0 : 0 ≤ Real.sqrt (4 * (δ : ℝ) + 1) := Real.sqrt_nonneg _
      have h1 : 4 * (δ : ℝ) + 1 = (Real.sqrt (4 * (δ : ℝ) + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
      nlinarith
    have hmul_r : ((δ - 2 : ℕ) : ℝ) ≤ ((w * (w - 3) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    exact ⟨hw4, Nat.cast_le.mp hmul_r⟩

/-- Characterization of `w₀(δ)`: for `δ ≥ 9`, `w₀(δ)` is the least integer `w ≥ 4` satisfying
`w * (w - 3) ≥ δ - 2`. -/
theorem w0_eq_sInf {δ : ℕ} (hδ : 9 ≤ δ) :
    w0 δ = sInf { w : ℕ | 4 ≤ w ∧ δ - 2 ≤ w * (w - 3) } := by
  let S : Set ℕ := { w : ℕ | 4 ≤ w ∧ δ - 2 ≤ w * (w - 3) }
  have hw0_mem : w0 δ ∈ S := (w0_mem_iff hδ (w0 δ)).mpr (Nat.le_ceil _)
  refine le_antisymm (le_csInf ⟨w0 δ, hw0_mem⟩ fun w hw => ?_) (Nat.sInf_le hw0_mem)
  exact Nat.ceil_le.mpr ((w0_mem_iff hδ w).mp hw)

/-- Equivalence **(1)** (`eq:strict`): `3 * w < δ + 4 ↔ 4 / (δ + w) > 3 / (δ + 1)`. -/
theorem eq3_1_strict {δ w : ℕ} (hδ : 1 ≤ δ) (hw : 1 ≤ w) :
    3 * w < δ + 4 ↔ (4 : ℝ) / ((δ + w : ℕ) : ℝ) > 3 / ((δ : ℝ) + 1) := by
  have h1 : (0 : ℝ) < ((δ + w : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
  rw [gt_iff_lt, div_lt_div_iff₀ h2 h1]
  push_cast
  constructor
  · intro h
    have hr : (3 * w : ℝ) < (δ + 4 : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hr : (3 * (w : ℝ)) < ((δ : ℝ) + 4) := by linarith
    exact_mod_cast hr

private lemma w0_eq_of_bounds {δ k : ℕ} (hδ : 9 ≤ δ) (hk : 5 ≤ k)
    (h1 : δ - 2 ≤ k * (k - 3)) (h2 : (k - 1) * (k - 4) < δ - 2) :
    w0 δ = k := by
  rw [w0_eq_sInf hδ]
  refine le_antisymm (Nat.sInf_le ⟨by omega, h1⟩) (le_csInf ⟨k, by omega, h1⟩ fun u hu => ?_)
  rcases hu with ⟨hu4, hu_mul⟩
  by_contra! hlt
  have hle : u ≤ k - 1 := by omega
  have hle' : u - 3 ≤ k - 4 := by omega
  have hmul : u * (u - 3) ≤ (k - 1) * (k - 4) := Nat.mul_le_mul hle hle'
  omega

theorem clique_params_bounds {δ : ℕ} (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) {w : ℕ}
    (hw : w = w0 δ ∨ w = wReg δ) :
    5 ≤ w ∧ δ - 2 ≤ w * (w - 3) ∧ 3 * w < δ + 4 ∧ w < δ - 2 ∧ w - 3 < δ - 2 := by
  have hδ9 : 9 ≤ δ := by omega
  have hw_range : w0 δ ≤ w ∧ w ≤ w0 δ + 1 := by
    rcases hw with rfl | rfl
    · exact ⟨le_rfl, by omega⟩
    · dsimp [wReg]
      split_ifs <;> omega
  have hw0_mem : 4 ≤ w0 δ ∧ δ - 2 ≤ w0 δ * (w0 δ - 3) :=
    (w0_mem_iff hδ9 (w0 δ)).mpr (Nat.le_ceil _)
  have hcov : δ - 2 ≤ w * (w - 3) := by
    have hmul : w0 δ * (w0 δ - 3) ≤ w * (w - 3) :=
      Nat.mul_le_mul hw_range.1 (by omega)
    omega
  have hw5_and_3w : 5 ≤ w ∧ 3 * w < δ + 4 := by
    rcases hδ with rfl | rfl | h18
    · have hw0 : w0 12 = 5 := w0_eq_of_bounds (by omega) (by omega) (by omega) (by omega)
      have hwreg : wReg 12 = 5 := by
        have hev : Even (12 * (12 + 5)) := by decide
        simp [wReg, hw0, hev]
      rcases hw with rfl | rfl <;> omega
    · have hw0 : w0 16 = 6 := w0_eq_of_bounds (by omega) (by omega) (by omega) (by omega)
      have hwreg : wReg 16 = 6 := by
        have hev : Even (16 * (16 + 6)) := by decide
        simp [wReg, hw0, hev]
      rcases hw with rfl | rfl <;> omega
    · by_cases h18_eq : δ = 18
      · subst h18_eq
        have hw0 : w0 18 = 6 := w0_eq_of_bounds (by omega) (by omega) (by omega) (by omega)
        have hwreg : wReg 18 = 6 := by
          have hev : Even (18 * (18 + 6)) := by decide
          simp [wReg, hw0, hev]
        rcases hw with rfl | rfl <;> omega
      · by_cases h19_eq : δ = 19
        · subst h19_eq
          have hw0 : w0 19 = 6 := w0_eq_of_bounds (by omega) (by omega) (by omega) (by omega)
          have hwreg : wReg 19 = 7 := by
            have hodd : ¬ Even (19 * (19 + 6)) := by decide
            simp [wReg, hw0, hodd]
          rcases hw with rfl | rfl <;> omega
        · by_cases h20_eq : δ = 20
          · subst h20_eq
            have hw0 : w0 20 = 6 := w0_eq_of_bounds (by omega) (by omega) (by omega) (by omega)
            have hwreg : wReg 20 = 6 := by
              have hev : Even (20 * (20 + 6)) := by decide
              simp [wReg, hw0, hev]
            rcases hw with rfl | rfl <;> omega
          · have h21 : 21 ≤ δ := by omega
            have hw0_ge7 : 7 ≤ w0 δ := by
              rw [w0_eq_sInf hδ9]
              refine le_csInf ⟨w0 δ, hw0_mem⟩ fun u hu => ?_
              rcases hu with ⟨_, hu_mul⟩
              by_contra! hlt
              have hle : u ≤ 6 := by omega
              have hmul : u * (u - 3) ≤ 6 * (6 - 3) := Nat.mul_le_mul hle (by omega)
              have h18 : 6 * (6 - 3) = 18 := rfl
              omega
            have hpred_not : ¬ (4 ≤ w0 δ - 1 ∧ δ - 2 ≤ (w0 δ - 1) * ((w0 δ - 1) - 3)) := by
              intro hmem
              have hle := (w0_eq_sInf hδ9).symm ▸ Nat.sInf_le hmem
              omega
            have hsub : (w0 δ - 1) - 3 = w0 δ - 4 := by omega
            rw [hsub] at hpred_not
            have hlt_mul : (w0 δ - 1) * (w0 δ - 4) < δ - 2 := by omega
            have h3u : 3 * w0 δ ≤ (w0 δ - 1) * (w0 δ - 4) + 3 := by
              have hfact : (w0 δ - 1) * (w0 δ - 4) + 3 =
                  (w0 δ - 1) * (w0 δ - 7) + 3 * w0 δ := by
                have h4 : w0 δ - 4 = (w0 δ - 7) + 3 := by omega
                rw [h4, mul_add]
                omega
              rw [hfact]
              omega
            omega
  exact ⟨hw5_and_3w.1, hcov, hw5_and_3w.2, by omega, by omega⟩

/-- Cyclic interval missed sets `M_j = { (j(w - 3) + t) mod s : 0 ≤ t < w - 3 }` for `0 ≤ j < w`. -/
def cliqueMissedSets (s w : ℕ) (j : Fin w) : Finset (Fin s) :=
  if hs : 0 < s then
    (Finset.range (w - 3)).image (fun t => ⟨(j.1 * (w - 3) + t) % s, Nat.mod_lt _ hs⟩)
  else
    ∅

private lemma add_mod_inj_of_lt {s a t₁ t₂ : ℕ} (_hs : 0 < s) (ht₁ : t₁ < s) (ht₂ : t₂ < s)
    (heq : (a + t₁) % s = (a + t₂) % s) : t₁ = t₂ := by
  have h1 : s * ((a + t₁) / s) + (a + t₁) % s = a + t₁ := Nat.div_add_mod _ _
  have h2 : s * ((a + t₂) / s) + (a + t₂) % s = a + t₂ := Nat.div_add_mod _ _
  rcases lt_trichotomy ((a + t₁) / s) ((a + t₂) / s) with h | h | h
  · have hm : s * ((a + t₁) / s + 1) ≤ s * ((a + t₂) / s) := Nat.mul_le_mul_left s h
    rw [mul_add, mul_one] at hm
    omega
  · rw [h] at h1
    omega
  · have hm : s * ((a + t₂) / s + 1) ≤ s * ((a + t₁) / s) := Nat.mul_le_mul_left s h
    rw [mul_add, mul_one] at hm
    omega

theorem cliqueMissedSets_card {s w : ℕ} (hw : 4 ≤ w) (hws : w - 3 < s) (j : Fin w) :
    (cliqueMissedSets s w j).card = w - 3 := by
  have _ := hw
  have hs : 0 < s := by omega
  unfold cliqueMissedSets
  rw [dite_eq_left hs, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
  have hmod : (j.1 * (w - 3) + t₁) % s = (j.1 * (w - 3) + t₂) % s :=
    congrArg Fin.val heq
  exact add_mod_inj_of_lt hs (by omega) (by omega) hmod

theorem cliqueMissedSets_cover {s w : ℕ} (hw : 4 ≤ w) (hws : w - 3 < s) (hcov : s ≤ w * (w - 3))
    (y : Fin s) :
    ∃ j : Fin w, y ∈ cliqueMissedSets s w j := by
  have hs : 0 < s := by omega
  have hb : 0 < w - 3 := by omega
  let q := y.1 / (w - 3)
  let r := y.1 % (w - 3)
  have hdiv : q * (w - 3) + r = y.1 := by
    rw [mul_comm]
    exact Nat.div_add_mod y.1 (w - 3)
  have hq : q < w := by
    by_contra! hge
    have hmul : w * (w - 3) ≤ q * (w - 3) := Nat.mul_le_mul_right (w - 3) hge
    omega
  have hr : r < w - 3 := Nat.mod_lt y.1 hb
  refine ⟨⟨q, hq⟩, ?_⟩
  unfold cliqueMissedSets
  rw [dite_eq_left hs, Finset.mem_image]
  refine ⟨r, Finset.mem_range.mpr hr, Fin.ext ?_⟩
  dsimp
  rw [hdiv, Nat.mod_eq_of_lt y.isLt]

private lemma mul_add_mod_eq {a s r : ℕ} (hr : r < s) : (a * s + r) % s = r := by
  induction a with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ a ih =>
    rw [Nat.succ_mul, add_right_comm, Nat.add_mod_right, ih]

private lemma mul_add_div_eq {a s r : ℕ} (hs : 0 < s) (hr : r < s) : (a * s + r) / s = a := by
  have hdiv : s * ((a * s + r) / s) + (a * s + r) % s = s * a + r := by
    rw [Nat.div_add_mod, mul_comm a s]
  rw [mul_add_mod_eq hr] at hdiv
  exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel hdiv)

private lemma card_filter_mod_eq (N s r : ℕ) (hs : 0 < s) (hr : r < s) :
    (Finset.univ.filter (fun k : Fin N => k.1 % s = r)).card =
      N / s + if r < N % s then 1 else 0 := by
  let M := N / s + if r < N % s then 1 else 0
  have hdivN : (N / s) * s + N % s = N := by
    rw [mul_comm]
    exact Nat.div_add_mod N s
  have hmodN : N % s < s := Nat.mod_lt N hs
  refine (Finset.card_bij (fun (a : Fin M) _ => ⟨a.1 * s + r, by
    let av : ℕ := a.1
    have ha_lt : av < N / s + if r < N % s then 1 else 0 := a.isLt
    by_cases hlt : r < N % s
    · rw [ite_eq_left hlt] at ha_lt
      have ha : av ≤ N / s := by omega
      have hm : av * s ≤ (N / s) * s := Nat.mul_le_mul_right s ha
      change av * s + r < N
      omega
    · rw [ite_eq_right hlt] at ha_lt
      have ha : av + 1 ≤ N / s := by omega
      have hm : (av + 1) * s ≤ (N / s) * s := Nat.mul_le_mul_right s ha
      rw [add_mul, one_mul] at hm
      change av * s + r < N
      omega⟩) ?_ ?_ ?_).symm.trans (Finset.card_fin M)
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mul_add_mod_eq hr
  · intro a₁ _ a₂ _ heq
    have h1 : a₁.1 * s + r = a₂.1 * s + r := congrArg Fin.val heq
    have h2 : a₁.1 * s = a₂.1 * s := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hs h2)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hdivk : (k.1 / s) * s + r = k.1 := by
      rw [mul_comm, ← hk]
      exact Nat.div_add_mod k.1 s
    have hk_lt : k.1 / s < M := by
      dsimp [M]
      by_cases hlt : r < N % s
      · rw [ite_eq_left hlt]
        by_contra! hge
        have hm : (N / s + 1) * s ≤ (k.1 / s) * s := Nat.mul_le_mul_right s hge
        rw [add_mul, one_mul] at hm
        omega
      · rw [ite_eq_right hlt]
        by_contra! hge
        have hm : (N / s) * s ≤ (k.1 / s) * s := Nat.mul_le_mul_right s hge
        omega
    refine ⟨⟨k.1 / s, hk_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    exact hdivk

private lemma missCount_cliqueMissedSets_eq {s w : ℕ} (hw : 4 ≤ w) (hws : w - 3 < s) (y : Fin s) :
    missCount (cliqueMissedSets s w) y =
      (Finset.univ.filter (fun k : Fin (w * (w - 3)) => k.1 % s = y.1)).card := by
  have hs : 0 < s := by omega
  have hb : 0 < w - 3 := by omega
  have h1 : missCount (cliqueMissedSets s w) y =
      (Finset.univ.filter (fun p : Fin w × Fin (w - 3) =>
        (p.1.1 * (w - 3) + p.2.1) % s = y.1)).card := by
    unfold missCount
    refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).symm
    · intro ⟨j, t⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      unfold cliqueMissedSets
      rw [dite_eq_left hs, Finset.mem_image]
      exact ⟨t.1, Finset.mem_range.mpr t.isLt, Fin.ext hp⟩
    · intro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ hj
      dsimp at hj
      subst hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have ht : t₁.1 = t₂.1 :=
        add_mod_inj_of_lt hs (by omega) (by omega) (hp₁.trans hp₂.symm)
      exact Prod.ext rfl (Fin.ext ht)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      unfold cliqueMissedSets at hj
      rw [dite_eq_left hs, Finset.mem_image] at hj
      obtain ⟨t, ht, hteq⟩ := hj
      rw [Finset.mem_range] at ht
      refine ⟨(j, ⟨t, ht⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg Fin.val hteq
  rw [h1]
  refine Finset.card_bij (fun p _ => ⟨p.1.1 * (w - 3) + p.2.1, by
    have hp1 : p.1.1 + 1 ≤ w := p.1.isLt
    have hm : (p.1.1 + 1) * (w - 3) ≤ w * (w - 3) := Nat.mul_le_mul_right _ hp1
    rw [add_mul, one_mul] at hm
    omega⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ heq
    have hval : p₁.1.1 * (w - 3) + p₁.2.1 = p₂.1.1 * (w - 3) + p₂.2.1 := congrArg Fin.val heq
    have hq1 : (p₁.1.1 * (w - 3) + p₁.2.1) / (w - 3) = p₁.1.1 := mul_add_div_eq hb p₁.2.isLt
    have hq2 : (p₂.1.1 * (w - 3) + p₂.2.1) / (w - 3) = p₂.1.1 := mul_add_div_eq hb p₂.2.isLt
    have hr1 : (p₁.1.1 * (w - 3) + p₁.2.1) % (w - 3) = p₁.2.1 := mul_add_mod_eq p₁.2.isLt
    have hr2 : (p₂.1.1 * (w - 3) + p₂.2.1) % (w - 3) = p₂.2.1 := mul_add_mod_eq p₂.2.isLt
    exact Prod.ext (Fin.ext (by rw [← hq1, ← hq2, hval])) (Fin.ext (by rw [← hr1, ← hr2, hval]))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hdivk : (k.1 / (w - 3)) * (w - 3) + k.1 % (w - 3) = k.1 := by
      rw [mul_comm]
      exact Nat.div_add_mod k.1 (w - 3)
    have hq : k.1 / (w - 3) < w := by
      by_contra! hge
      have hm : w * (w - 3) ≤ (k.1 / (w - 3)) * (w - 3) := Nat.mul_le_mul_right (w - 3) hge
      omega
    refine ⟨(⟨k.1 / (w - 3), hq⟩, ⟨k.1 % (w - 3), Nat.mod_lt _ hb⟩), ?_, Fin.ext hdivk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hdivk]
    exact hk

theorem cliqueMissedSets_missCount_bounds {s w : ℕ} (hw : 4 ≤ w) (hws : w < s)
    (hcov : s ≤ w * (w - 3)) :
    (∀ y : Fin s, 1 ≤ missCount (cliqueMissedSets s w) y ∧
      missCount (cliqueMissedSets s w) y ≤ w - 3) ∧
    (∀ y₁ y₂ : Fin s, missCount (cliqueMissedSets s w) y₁ ≤
      missCount (cliqueMissedSets s w) y₂ + 1) := by
  have hs : 0 < s := by omega
  have hb : 0 < w - 3 := by omega
  have hformula : ∀ y : Fin s,
      missCount (cliqueMissedSets s w) y =
        w * (w - 3) / s + if y.1 < w * (w - 3) % s then 1 else 0 := fun y => by
    rw [missCount_cliqueMissedSets_eq hw (by omega) y,
      card_filter_mod_eq (w * (w - 3)) s y.1 hs y.isLt]
  have hdiv_ge : 1 ≤ w * (w - 3) / s := Nat.div_pos hcov hs
  have hdiv_lt : w * (w - 3) / s < w - 3 := by
    rw [Nat.div_lt_iff_lt_mul hs, mul_comm (w - 3) s]
    exact Nat.mul_lt_mul_of_pos_right hws hb
  constructor
  · intro y
    rw [hformula y]
    split_ifs <;> omega
  · intro y₁ y₂
    rw [hformula y₁, hformula y₂]
    split_ifs <;> omega

theorem cliqueFamily_parity {δ w : ℕ} (hδ : 12 ≤ δ) (hw : 5 ≤ w) :
    Even ((((δ - 2 : ℕ) : ℤ) * (((δ - 2 : ℕ) : ℤ) - (w : ℤ)) +
      (w : ℤ) * ((w : ℤ) - 3))) ↔ Even (δ * (δ + w)) := by
  have _ := hw
  have hw_even : Even ((w : ℤ) * ((w : ℤ) - 1)) := by
    rcases Int.even_or_odd (w : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * ((w : ℤ) - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨(w : ℤ) * k, ?_⟩
      rw [hk]
      ring
  have hid : (((δ - 2 : ℕ) : ℤ) * (((δ - 2 : ℕ) : ℤ) - (w : ℤ)) + (w : ℤ) * ((w : ℤ) - 3)) =
      ((δ * (δ + w) : ℕ) : ℤ) + (w : ℤ) * ((w : ℤ) - 1) +
        2 * (2 - 2 * (δ : ℤ) - (δ : ℤ) * (w : ℤ)) := by
    rw [Int.ofNat_sub (by omega)]
    push_cast
    ring
  rw [hid]
  have hev_nat : Even (((δ * (δ + w) : ℕ) : ℤ)) ↔ Even (δ * (δ + w)) := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k.toNat, by omega⟩
    · rintro ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      push_cast [hk]
      ring
  rw [← hev_nat]
  obtain ⟨m, hm⟩ := hw_even
  let c : ℤ := m + (2 - 2 * (δ : ℤ) - (δ : ℤ) * (w : ℤ))
  have hid2 : ((δ * (δ + w) : ℕ) : ℤ) + (w : ℤ) * ((w : ℤ) - 1) +
      2 * (2 - 2 * (δ : ℤ) - (δ : ℤ) * (w : ℤ)) =
      ((δ * (δ + w) : ℕ) : ℤ) + 2 * c := by
    dsimp [c]
    rw [hm]
    ring
  rw [hid2]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - c, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + c, by omega⟩

private lemma bot_degree_eq_zero {V : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    (v : V) : (⊥ : SimpleGraph V).degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [SimpleGraph.mem_neighborFinset] at hu
  exact hu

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
/-- Section 3 clique-block family with `w = w₀(δ)` (minimum degree `δ`, `γ_c = 4L - 2`) for
`δ ∈ {12, 16}` or `δ ≥ 18`, all `L ≥ 2`. -/
theorem cliqueFamily_minDegree {δ : ℕ} (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * (δ + w0 δ))),
      RealizesBlockParams δ 4 (δ + w0 δ) L G := by
  obtain ⟨hw5, hcov_nat, _, hws, hw3s⟩ := clique_params_bounds hδ (Or.inl rfl)
  have hδ12 : 12 ≤ δ := by omega
  let M := cliqueMissedSets (δ - 2) (w0 δ)
  have hM_strict : ∀ j : Fin (w0 δ), M j ⊂ Finset.univ := by
    intro j
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hcard := congrArg Finset.card heq
    rw [cliqueMissedSets_card (by omega) hw3s j, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hM_card : ∀ j : Fin (w0 δ),
      (M j).card + 2 + (⊥ : SimpleGraph (Fin (w0 δ))).degree j = w0 δ - 1 := by
    intro j
    rw [cliqueMissedSets_card (by omega) hw3s j, bot_degree_eq_zero j]
    omega
  obtain ⟨hc_upper_all, _⟩ := cliqueMissedSets_missCount_bounds (by omega) hws hcov_nat
  have hc_upper : ∀ y : Fin (δ - 2), missCount M y ≤ w0 δ - 1 := fun y =>
    (hc_upper_all y).2.trans (by omega)
  let T := SimpleGraph.LooplessMultigraph.cycleWiring L
  have hT_conn : T.Connected := SimpleGraph.LooplessMultigraph.cycleWiring_connected hL
  have hT_reg : T.IsRegularOfDegree 2 :=
    SimpleGraph.LooplessMultigraph.cycleWiring_isRegularOfDegree hL
  obtain ⟨assign⟩ := exists_portalAssign (P := Fin 2) (by simpa using hT_reg)
  let G_S := SimpleGraph.completeGraph (Fin (δ - 2))
  let B := missedSetBlock (by omega : 1 ≤ 2) (by omega : 2 < δ) (by omega : 2 ≤ w0 δ)
    (⊥ : SimpleGraph (Fin (w0 δ))) M hM_strict G_S
  let G₀ := wiredGraph B T assign
  have hG₀_conn : G₀.Connected := wiredGraph_connected B hT_conn assign
  have hG₀_min : G₀.minDegree = δ :=
    prop4_missed_minDegree (by omega) (by omega) (by omega) (⊥) M hM_strict hM_card hc_upper
      (by simpa using hL) hT_conn hT_reg assign
  have hG₀_cd : connectedDomNumber G₀ = 4 * L - 2 := by
    have hcd := prop4_missed_edgeless (by omega : 1 ≤ 2) (by omega : 2 < δ) (by omega : 2 ≤ w0 δ)
      (⊥) M hM_strict (by simpa using hL) hT_conn hT_reg assign G_S rfl
      (cliqueMissedSets_cover (by omega) hw3s hcov_nat)
    simpa using hcd
  have hm : Fintype.card (Fin 2) + Fintype.card (Fin (δ - 2)) + Fintype.card (Fin (w0 δ)) =
      δ + w0 δ := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  have hG_conn : G.Connected := e.connected_iff.mpr hG₀_conn
  have hG_min : G.minDegree = δ := by
    convert e.minDegree_eq.trans hG₀_min
  have hG_cd : connectedDomNumber G = 4 * L - 2 :=
    (connectedDomNumber_eq_of_iso e).trans hG₀_cd
  have hG_max : (maxLeaves G : ℝ) =
      (1 - (4 : ℝ) / ((δ + w0 δ : ℕ) : ℝ)) * ((L * (δ + w0 δ) : ℕ) : ℝ) + 2 := by
    have h4L : 4 * L ≤ L * (δ + w0 δ) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left L (by omega : 4 ≤ δ + w0 δ)
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by rw [Fintype.card_fin]; omega) hG_conn
    rw [Fintype.card_fin, hG_cd] at hmax
    have hle1 : 4 * L - 2 ≤ L * (δ + w0 δ) := by omega
    have hle2 : 2 ≤ 4 * L := by omega
    rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    have hpos : ((δ : ℝ) + (w0 δ : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨G, hG_conn, hG_min, hG_cd, hG_max⟩

open Classical in
/-- Section 3 regular clique-block family with `w = w_reg(δ)` (`δ`-regular, `γ_c = 4L - 2`) for
`δ ∈ {12, 16}` or `δ ≥ 18`, all `L ≥ 2`. -/
theorem cliqueFamily_regular {δ : ℕ} (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) {L : ℕ} (hL : 2 ≤ L) :
    ∃ G : SimpleGraph (Fin (L * (δ + wReg δ))),
      RealizesBlockParams δ 4 (δ + wReg δ) L G ∧ G.IsRegularOfDegree δ := by
  obtain ⟨hw5, hcov_nat, _, hws, hw3s⟩ := clique_params_bounds hδ (Or.inr rfl)
  have hδ12 : 12 ≤ δ := by omega
  let w := wReg δ
  let M := cliqueMissedSets (δ - 2) w
  have hM_strict : ∀ j : Fin w, M j ⊂ Finset.univ := by
    intro j
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => ?_⟩
    have hcard := congrArg Finset.card heq
    rw [cliqueMissedSets_card (by omega) hw3s j, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hM_card : ∀ j : Fin w,
      (M j).card + 2 + (⊥ : SimpleGraph (Fin w)).degree j = w - 1 := by
    intro j
    rw [cliqueMissedSets_card (by omega) hw3s j, bot_degree_eq_zero j]
    omega
  obtain ⟨hc_upper_all, hc_diff⟩ := cliqueMissedSets_missCount_bounds (by omega) hws hcov_nat
  have hc_upper : ∀ y : Fin (δ - 2), missCount M y ≤ w - 1 := fun y =>
    (hc_upper_all y).2.trans (by omega)
  have hc_lower : ∀ y : Fin (δ - 2), (w : ℤ) - ((δ - 2 : ℕ) : ℤ) ≤ (missCount M y : ℤ) := fun y => by
    omega
  have heven_prod : Even (δ * (δ + w)) := by
    dsimp [w, wReg]
    by_cases he : Even (δ * (δ + w0 δ))
    · rw [ite_eq_left he]
      exact he
    · rw [ite_eq_right he]
      have hnot : ¬ Even (δ + w0 δ) := fun h => he (h.mul_left δ)
      have hodd : Odd (δ + w0 δ) := Nat.not_even_iff_odd.mp hnot
      have hev_add : Even (δ + (w0 δ + 1)) := by
        rw [← add_assoc]
        exact hodd.add_odd odd_one
      exact hev_add.mul_left δ
  have hpar : Even (((δ - 2 : ℕ) : ℤ) * (((δ - 2 : ℕ) : ℤ) - (w : ℤ)) +
      ∑ j : Fin w, ((M j).card : ℤ)) := by
    have hsum : ∑ j : Fin w, ((M j).card : ℤ) = (w : ℤ) * ((w : ℤ) - 3) := by
      have hcard : ∀ j : Fin w, ((M j).card : ℤ) = (w : ℤ) - 3 := fun j => by
        rw [cliqueMissedSets_card (by omega) hw3s j, Int.ofNat_sub (by omega)]
        rfl
      simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    exact (cliqueFamily_parity hδ12 hw5).mpr heven_prod
  let T := SimpleGraph.LooplessMultigraph.cycleWiring L
  have hT_conn : T.Connected := SimpleGraph.LooplessMultigraph.cycleWiring_connected hL
  have hT_reg : T.IsRegularOfDegree 2 :=
    SimpleGraph.LooplessMultigraph.cycleWiring_isRegularOfDegree hL
  obtain ⟨assign⟩ := exists_portalAssign (P := Fin 2) (by simpa using hT_reg)
  obtain ⟨G_S, hG₀_reg⟩ := prop4_missed_regular (by omega : 1 ≤ 2) (by omega : 2 < δ)
    (by omega : 2 ≤ w) (⊥) M hM_strict hM_card hc_upper (by simpa using hL) hT_conn hT_reg
    assign hc_diff hc_lower hpar
  let B := missedSetBlock (by omega : 1 ≤ 2) (by omega : 2 < δ) (by omega : 2 ≤ w)
    (⊥ : SimpleGraph (Fin w)) M hM_strict G_S
  let G₀ := wiredGraph B T assign
  have hG₀_conn : G₀.Connected := wiredGraph_connected B hT_conn assign
  have hG₀_cd : connectedDomNumber G₀ = 4 * L - 2 := by
    have hcd := prop4_missed_edgeless (by omega : 1 ≤ 2) (by omega : 2 < δ) (by omega : 2 ≤ w)
      (⊥) M hM_strict (by simpa using hL) hT_conn hT_reg assign G_S rfl
      (cliqueMissedSets_cover (by omega) hw3s hcov_nat)
    simpa using hcd
  have hm : Fintype.card (Fin 2) + Fintype.card (Fin (δ - 2)) + Fintype.card (Fin w) = δ + w := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  have hG_conn : G.Connected := e.connected_iff.mpr hG₀_conn
  have hG_reg : G.IsRegularOfDegree δ := fun v => (iso_degree_eq e v).trans (hG₀_reg (e v))
  have h4L : 4 * L ≤ L * (δ + w) := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left L (by omega : 4 ≤ δ + w)
  have : Nonempty (Fin (L * (δ + w))) := ⟨⟨0, by omega⟩⟩
  have hG_min : G.minDegree = δ := minDegree_eq_of_isRegularOfDegree hG_reg
  have hG_cd : connectedDomNumber G = 4 * L - 2 :=
    (connectedDomNumber_eq_of_iso e).trans hG₀_cd
  have hG_max : (maxLeaves G : ℝ) =
      (1 - (4 : ℝ) / ((δ + w : ℕ) : ℝ)) * ((L * (δ + w) : ℕ) : ℝ) + 2 := by
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by rw [Fintype.card_fin]; omega) hG_conn
    rw [Fintype.card_fin, hG_cd] at hmax
    have hle1 : 4 * L - 2 ≤ L * (δ + w) := by omega
    have hle2 : 2 ≤ 4 * L := by omega
    rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    have hpos : ((δ : ℝ) + (w : ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨G, ⟨hG_conn, hG_min, hG_cd, hG_max⟩, hG_reg⟩

/-- Missed sets `M_j = {2j, 2j + 1}` for `δ = 15`, `p = 3`, `s = 12`, `w = 6`. -/
def degree15MissedSets (j : Fin 6) : Finset (Fin 12) :=
  {⟨2 * j.1, by omega⟩, ⟨2 * j.1 + 1, by omega⟩}

private lemma degree15MissedSets_strict : ∀ j : Fin 6, degree15MissedSets j ⊂ Finset.univ := by
  decide

private lemma degree15MissedSets_card : ∀ j : Fin 6, (degree15MissedSets j).card = 2 := by
  decide

private lemma degree15MissedSets_missCount : ∀ y : Fin 12, missCount degree15MissedSets y = 1 := by
  decide

private lemma degree15MissedSets_cover :
    ∀ y : Fin 12, ∃ j : Fin 6, y ∈ degree15MissedSets j := by
  decide

open Classical in
/-- Section 3 regular three-portal clique-block family for `δ = 15` (`m = 21`, `b = 4`, even
`L ≥ 2`). -/
theorem degree15_regular {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 21)),
      RealizesBlockParams 15 4 21 L G ∧ G.IsRegularOfDegree 15 := by
  have hM_card : ∀ j : Fin 6,
      (degree15MissedSets j).card + 3 + (⊥ : SimpleGraph (Fin 6)).degree j = 6 - 1 := by
    intro j
    rw [degree15MissedSets_card j, bot_degree_eq_zero j]
  have hc_upper : ∀ y : Fin (15 - 3), missCount degree15MissedSets y ≤ 6 - 1 := fun y => by
    rw [degree15MissedSets_missCount y]
    omega
  have hc_diff : ∀ y₁ y₂ : Fin (15 - 3),
      missCount degree15MissedSets y₁ ≤ missCount degree15MissedSets y₂ + 1 := fun y₁ y₂ => by
    rw [degree15MissedSets_missCount y₁, degree15MissedSets_missCount y₂]
    omega
  have hc_lower : ∀ y : Fin (15 - 3),
      (6 : ℤ) - ((15 - 3 : ℕ) : ℤ) ≤ (missCount degree15MissedSets y : ℤ) := fun y => by
    rw [degree15MissedSets_missCount y]
    omega
  have hpar : Even (((15 - 3 : ℕ) : ℤ) * (((15 - 3 : ℕ) : ℤ) - (6 : ℤ)) +
      ∑ j : Fin 6, ((degree15MissedSets j).card : ℤ)) := by
    have hsum : ∑ j : Fin 6, ((degree15MissedSets j).card : ℤ) = 12 := by
      simp [degree15MissedSets_card]
    rw [hsum]
    exact ⟨42, by norm_num⟩
  let T := SimpleGraph.LooplessMultigraph.cubicWiring L hEven
  have hT_conn : T.Connected := SimpleGraph.LooplessMultigraph.cubicWiring_connected hL hEven
  have hT_reg : T.IsRegularOfDegree 3 :=
    SimpleGraph.LooplessMultigraph.cubicWiring_isRegularOfDegree hL hEven
  obtain ⟨assign⟩ := exists_portalAssign (P := Fin 3) (by simpa using hT_reg)
  obtain ⟨G_S, hG₀_reg⟩ := prop4_missed_regular (by omega : 1 ≤ 3) (by omega : 3 < 15)
    (by omega : 2 ≤ 6) (⊥) degree15MissedSets degree15MissedSets_strict hM_card hc_upper
    (by simpa using hL) hT_conn hT_reg assign hc_diff hc_lower hpar
  let B := missedSetBlock (by omega : 1 ≤ 3) (by omega : 3 < 15) (by omega : 2 ≤ 6)
    (⊥ : SimpleGraph (Fin 6)) degree15MissedSets degree15MissedSets_strict G_S
  let G₀ := wiredGraph B T assign
  have hG₀_conn : G₀.Connected := wiredGraph_connected B hT_conn assign
  have hG₀_cd : connectedDomNumber G₀ = 4 * L - 2 := by
    have hcd := prop4_missed_edgeless (by omega : 1 ≤ 3) (by omega : 3 < 15) (by omega : 2 ≤ 6)
      (⊥) degree15MissedSets degree15MissedSets_strict (by simpa using hL) hT_conn hT_reg
      assign G_S rfl degree15MissedSets_cover
    simpa using hcd
  have hm : Fintype.card (Fin 3) + Fintype.card (Fin (15 - 3)) + Fintype.card (Fin 6) = 21 := by
    simp
  obtain ⟨G, ⟨e⟩⟩ := wiredGraph_transfer_fin hm B T assign
  have hG_conn : G.Connected := e.connected_iff.mpr hG₀_conn
  have hG_reg : G.IsRegularOfDegree 15 := fun v => (iso_degree_eq e v).trans (hG₀_reg (e v))
  have : Nonempty (Fin (L * 21)) := ⟨⟨0, by omega⟩⟩
  have hG_min : G.minDegree = 15 := minDegree_eq_of_isRegularOfDegree hG_reg
  have hG_cd : connectedDomNumber G = 4 * L - 2 :=
    (connectedDomNumber_eq_of_iso e).trans hG₀_cd
  have hG_max : (maxLeaves G : ℝ) = (1 - (4 : ℝ) / (21 : ℝ)) * ((L * 21 : ℕ) : ℝ) + 2 := by
    have hmax := maxLeaves_eq_sub_connectedDomNumber G (by rw [Fintype.card_fin]; omega) hG_conn
    rw [Fintype.card_fin, hG_cd] at hmax
    have hle1 : 4 * L - 2 ≤ L * 21 := by omega
    have hle2 : 2 ≤ 4 * L := by omega
    rw [hmax, Nat.cast_sub hle1, Nat.cast_sub hle2]
    push_cast
    ring
  exact ⟨G, ⟨hG_conn, hG_min, hG_cd, hG_max⟩, hG_reg⟩

end LinialCounterexamples
