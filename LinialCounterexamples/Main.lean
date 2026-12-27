module

public import LinialCounterexamples.Introduction
public import LinialCounterexamples.CliqueFamily
public import LinialCounterexamples.CoveringFamily
public import LinialCounterexamples.Gadget.Degree9
public import LinialCounterexamples.Gadget.Degree11

/-! # Main results and concluding remarks

Assembles **Theorem 1** (`thm:main`, general statement and parts (i), (ii), (iii)), the
refutation of Linial's conjecture for all `δ ≥ 9`, the `δ = 9` example from Section 1, Table 2's
asymptotic bounds, and the Section 6 remark on `δ ∈ {6, 7, 8}`.
-/

@[expose] public section

namespace LinialCounterexamples

open Classical in
/-- **Theorem 1(i)** (`thm:main`). Explicit clique-block parameters `(4, δ + w₀(δ))` and regular
parameters `(4, δ + w_reg(δ))` for `δ ∈ {12, 16}` or `δ ≥ 18`, existing for all `L ≥ 2`. -/
theorem theorem1_part1 (δ : ℕ) (hδ : δ = 12 ∨ δ = 16 ∨ 18 ≤ δ) :
    ((4 : ℝ) / ((δ + w0 δ : ℕ) : ℝ) > 3 / ((δ : ℝ) + 1) ∧
      ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * (δ + w0 δ))),
        RealizesBlockParams δ 4 (δ + w0 δ) L G) ∧
    ((4 : ℝ) / ((δ + wReg δ : ℕ) : ℝ) > 3 / ((δ : ℝ) + 1) ∧
      ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * (δ + wReg δ))),
        RealizesBlockParams δ 4 (δ + wReg δ) L G ∧ G.IsRegularOfDegree δ) := by
  have hw0 := clique_params_bounds hδ (Or.inl rfl)
  have hwR := clique_params_bounds hδ (Or.inr rfl)
  refine ⟨⟨(eq3_1_strict (by omega) (by omega)).mp hw0.2.2.1,
    fun _ hL => cliqueFamily_minDegree hδ hL⟩,
    ⟨(eq3_1_strict (by omega) (by omega)).mp hwR.2.2.1,
    fun _ hL => cliqueFamily_regular hδ hL⟩⟩

open Classical in
/-- **Theorem 1(ii)** (`thm:main`). Explicit regular parameters for `δ ∈ {10, 13, 14, 15, 17}`. -/
theorem theorem1_part2 :
    ((5 : ℝ) / 18 > 3 / 11 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 18)),
      RealizesBlockParams 10 5 18 L G ∧ G.IsRegularOfDegree 10) ∧
    ((5 : ℝ) / 23 > 3 / 14 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 13 5 23 L G ∧ G.IsRegularOfDegree 13) ∧
    ((5 : ℝ) / 24 > 3 / 15 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 24)),
      RealizesBlockParams 14 5 24 L G ∧ G.IsRegularOfDegree 14) ∧
    ((4 : ℝ) / 21 > 3 / 16 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 21)),
      RealizesBlockParams 15 4 21 L G ∧ G.IsRegularOfDegree 15) ∧
    ((5 : ℝ) / 29 > 3 / 18 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 29)),
      RealizesBlockParams 17 5 29 L G ∧ G.IsRegularOfDegree 17) := by
  refine ⟨⟨by norm_num, fun _ hL => degree10_regular hL⟩,
    ⟨by norm_num, fun _ hL hEven => degree13_regular hL hEven⟩,
    ⟨by norm_num, fun _ hL => degree14_regular hL⟩,
    ⟨by norm_num, fun _ hL hEven => degree15_regular hL hEven⟩,
    ⟨by norm_num, fun _ hL hEven => degree17_regular hL hEven⟩⟩

open Classical in
/-- **Theorem 1(iii)** (`thm:main`). Explicit parameters for `δ = 9` (9-regular, even `L ≥ 2`)
and `δ = 11` (minimum degree 11, all `L ≥ 2`). -/
theorem theorem1_part3 :
    ((7 : ℝ) / 23 > 3 / 10 ∧ ∀ L : ℕ, 2 ≤ L → Even L → ∃ G : SimpleGraph (Fin (L * 23)),
      RealizesBlockParams 9 7 23 L G ∧ G.IsRegularOfDegree 9) ∧
    ((8 : ℝ) / 31 > 3 / 12 ∧ ∀ L : ℕ, 2 ≤ L → ∃ G : SimpleGraph (Fin (L * 31)),
      RealizesBlockParams 11 8 31 L G) := by
  refine ⟨⟨by norm_num, fun _ hL hEven => degree9_regular hL hEven⟩,
    ⟨by norm_num, fun _ hL => degree11_minDegree hL⟩⟩

open Classical in
/-- **Theorem 1** (`thm:main`). For every integer `δ ≥ 9`, there exist positive integers `b, m`
with `b / m > 3 / (δ + 1)` and connected simple graphs `G` on `L * m` vertices of minimum degree
`δ` satisfying `γ_c(G) = b * L - 2` and `L_max(G) = (1 - b / m) * (L * m) + 2` for all `L ≥ 2`
(all even `L ≥ 2` when `δ ∈ {9, 13, 15, 17}`), with `δ`-regular realizations when `δ ≠ 11`. -/
theorem theorem1 (δ : ℕ) (hδ : 9 ≤ δ) :
    ∃ b m : ℕ, 0 < b ∧ 0 < m ∧ (b : ℝ) / (m : ℝ) > 3 / ((δ : ℝ) + 1) ∧
      ∀ L : ℕ, 2 ≤ L → (δ = 9 ∨ δ = 13 ∨ δ = 15 ∨ δ = 17 → Even L) →
        ∃ G : SimpleGraph (Fin (L * m)),
          RealizesBlockParams δ b m L G ∧
          (δ ≠ 11 → G.IsRegularOfDegree δ) := by
  have regCase {b m : ℕ} (hb : 0 < b) (hm : 0 < m) (hslope : (b : ℝ) / (m : ℝ) > 3 / ((δ : ℝ) + 1))
      (hf : ∀ L, 2 ≤ L → (δ = 9 ∨ δ = 13 ∨ δ = 15 ∨ δ = 17 → Even L) →
        ∃ G : SimpleGraph (Fin (L * m)), RealizesBlockParams δ b m L G ∧ G.IsRegularOfDegree δ) :
      ∃ b m : ℕ, 0 < b ∧ 0 < m ∧ (b : ℝ) / (m : ℝ) > 3 / ((δ : ℝ) + 1) ∧
        ∀ L : ℕ, 2 ≤ L → (δ = 9 ∨ δ = 13 ∨ δ = 15 ∨ δ = 17 → Even L) →
          ∃ G : SimpleGraph (Fin (L * m)),
            RealizesBlockParams δ b m L G ∧ (δ ≠ 11 → G.IsRegularOfDegree δ) :=
    ⟨b, m, hb, hm, hslope, fun L hL he => let ⟨G, hG, hr⟩ := hf L hL he; ⟨G, hG, fun _ => hr⟩⟩
  rcases (by omega :
      δ = 9 ∨ δ = 10 ∨ δ = 11 ∨ δ = 13 ∨ δ = 14 ∨ δ = 15 ∨ δ = 17 ∨
      (δ = 12 ∨ δ = 16 ∨ 18 ≤ δ)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hmain
  · exact regCase (by omega) (by omega) (by norm_num) fun L hL he => theorem1_part3.1.2 L hL (he (Or.inl rfl))
  · exact regCase (by omega) (by omega) (by norm_num) fun L hL _ => theorem1_part2.1.2 L hL
  · exact ⟨8, 31, by omega, by omega, by norm_num, fun L hL _ =>
      let ⟨G, hG⟩ := theorem1_part3.2.2 L hL; ⟨G, hG, fun hne => (hne rfl).elim⟩⟩
  · exact regCase (by omega) (by omega) (by norm_num) fun L hL he => theorem1_part2.2.1.2 L hL (he (Or.inr (Or.inl rfl)))
  · exact regCase (by omega) (by omega) (by norm_num) fun L hL _ => theorem1_part2.2.2.1.2 L hL
  · exact regCase (by omega) (by omega) (by norm_num) fun L hL he => theorem1_part2.2.2.2.1.2 L hL (he (Or.inr (Or.inr (Or.inl rfl))))
  · exact regCase (by omega) (by omega) (by norm_num) fun L hL he => theorem1_part2.2.2.2.2.2 L hL (he (Or.inr (Or.inr (Or.inr rfl))))
  · obtain ⟨_, hslope, hfam⟩ := theorem1_part1 δ hmain
    exact regCase (b := 4) (by omega) (Nat.add_pos_left (by omega) _) hslope fun L hL _ => hfam L hL

/-- Refutation of Linial's conjecture for all minimum degrees `δ ≥ 9`. -/
theorem linial_conjecture_fails (δ : ℕ) (hδ : 9 ≤ δ) : ¬ LinialConjectureFor δ := by
  obtain ⟨b, m, hb, hm, hslope, hfam⟩ := theorem1 δ hδ
  refine not_linialConjectureFor_of_family (by omega) hb hm hslope (fun L₀ => ?_)
  let L := 2 * max L₀ 1
  have hEven : Even L := ⟨max L₀ 1, by omega⟩
  obtain ⟨G, ⟨hG_conn, hG_min, hG_cd, _⟩, _⟩ := hfam L (by omega) (fun _ => hEven)
  exact ⟨L, by omega, by omega, G, hG_conn, hG_min.ge, hG_cd.ge⟩

open Classical in
/-- Section 1 concrete example at `δ = 9`: `n = 23L`, `L_max(G) = 16L + 2`, and `16/23 < 7/10`. -/
theorem delta9_example {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ G : SimpleGraph (Fin (L * 23)),
      G.Connected ∧ G.IsRegularOfDegree 9 ∧ maxLeaves G = 16 * L + 2 ∧
      (16 : ℝ) / 23 < 7 / 10 := by
  obtain ⟨G, ⟨hG_conn, _, _, hG_max⟩, hG_reg⟩ := degree9_regular hL hEven
  have hmax_real : (maxLeaves G : ℝ) = ((16 * L + 2 : ℕ) : ℝ) := by
    rw [hG_max]
    push_cast
    ring
  exact ⟨G, hG_conn, hG_reg, Nat.cast_injective (R := ℝ) hmax_real, by norm_num⟩

/-- Table 2 (`tab:bounds`) upper-bound vs Linial-target inequalities for `9 ≤ δ ≤ 18`. -/
theorem table2_bounds :
    (16 : ℝ) / 23 < 7 / 10 ∧
    (13 : ℝ) / 18 < 8 / 11 ∧
    (23 : ℝ) / 31 < 9 / 12 ∧
    (13 : ℝ) / 17 < 10 / 13 ∧
    (18 : ℝ) / 23 < 11 / 14 ∧
    (19 : ℝ) / 24 < 12 / 15 ∧
    (17 : ℝ) / 21 < 13 / 16 ∧
    (18 : ℝ) / 22 < 14 / 17 ∧
    (24 : ℝ) / 29 < 15 / 18 ∧
    (20 : ℝ) / 24 < 16 / 19 := by
  norm_num

/-- **Section 6 Remark** (`rem:small_degrees`). For `δ ≥ 3` (in particular `δ ∈ {6, 7, 8}`), when
a connected rooted gadget `(W, a)` of order `w` with `deg_W(a) = 2` and all other degrees `≥ δ`
is attached to a `K_δ` necklace, its connected domination slope `(γ_c(W; a) + 3) / (δ + w)`
exceeds `3 / (δ + 1)` if and only if `γ_c(W; a) > (3w - 3) / (δ + 1)`, and any such gadget
gives a counterexample family for `δ`. -/
theorem remark6_small_degrees {δ : ℕ} (hδ : 3 ≤ δ)
    {V_W : Type*} [Fintype V_W] (W : SimpleGraph V_W) [DecidableRel W.Adj]
    (hW : W.Connected) (a : V_W)
    (hdeg_a : W.degree a = 2) (hdeg_other : ∀ v : V_W, v ≠ a → δ ≤ W.degree v) :
    (((rootedConnectedDomNumber W a + 3 : ℕ) : ℝ) / ((δ + Fintype.card V_W : ℕ) : ℝ) >
        3 / ((δ : ℝ) + 1) ↔
      (rootedConnectedDomNumber W a : ℝ) >
        (3 * (Fintype.card V_W : ℝ) - 3) / ((δ : ℝ) + 1)) ∧
    ((rootedConnectedDomNumber W a : ℝ) >
        (3 * (Fintype.card V_W : ℝ) - 3) / ((δ : ℝ) + 1) →
      ¬ LinialConjectureFor δ) := by
  have hiff :
      ((rootedConnectedDomNumber W a + 3 : ℕ) : ℝ) / ((δ + Fintype.card V_W : ℕ) : ℝ) >
          3 / ((δ : ℝ) + 1) ↔
        (rootedConnectedDomNumber W a : ℝ) >
          (3 * (Fintype.card V_W : ℝ) - 3) / ((δ : ℝ) + 1) := by
    have hδ1 : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
    have hdw : (0 : ℝ) < ((δ + Fintype.card V_W : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    rw [gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ hδ1 hdw, div_lt_iff₀ hδ1]
    push_cast
    constructor <;> intro h <;> linarith
  refine ⟨hiff, fun hgt => ?_⟩
  have hslope := hiff.mpr hgt
  refine not_linialConjectureFor_of_family hδ (by omega) (by omega) hslope (fun L₀ => ?_)
  let L := max L₀ 2
  have hL2 : 2 ≤ L := le_max_right L₀ 2
  obtain ⟨G, hG_conn, hG_min, hG_cd, _⟩ :=
    lemma5_attachment (δ := δ) (p := 2) (by omega) (by omega)
      W hW a hdeg_a hdeg_other hL2
      (SimpleGraph.LooplessMultigraph.cycleWiring L)
      (SimpleGraph.LooplessMultigraph.cycleWiring_connected hL2)
      (SimpleGraph.LooplessMultigraph.cycleWiring_isRegularOfDegree hL2)
  exact ⟨L, le_max_left L₀ 2, by omega, G, hG_conn, hG_min.ge, hG_cd.ge⟩

end LinialCounterexamples
