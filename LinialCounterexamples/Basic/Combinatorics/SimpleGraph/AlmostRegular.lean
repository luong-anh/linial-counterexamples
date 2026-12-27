module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Almost-regular degree sequence realization

General graph theory results for realizing degree sequences whose values lie in `[0, s - 1]`,
differ by at most `1`, and have even sum (**Lemma 3**, `lem:regular`).
-/

@[expose] public section

namespace SimpleGraph

open Finset

private lemma card_edgeFinset_congr {V : Type*} {G : SimpleGraph V}
    (f₁ f₂ : Fintype G.edgeSet) :
    @Finset.card _ (@SimpleGraph.edgeFinset V G f₁) =
      @Finset.card _ (@SimpleGraph.edgeFinset V G f₂) := by
  cases Subsingleton.elim f₁ f₂
  rfl

private lemma degree_congr {V : Type*} {G : SimpleGraph V} {v : V}
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ := by
  cases Subsingleton.elim f₁ f₂
  rfl

private lemma sum_split_two {α : Type*} [Fintype α] [DecidableEq α] {u v : α} (huv : u ≠ v)
    (f : α → ℕ) :
    ∑ w, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), add_assoc]

open Classical in
private lemma switch_degree_sq_lt {s : ℕ} (G : SimpleGraph (Fin s)) {u v : Fin s}
    (hdeg : G.degree v + 2 ≤ G.degree u) :
    ∃ G' : SimpleGraph (Fin s),
      #G'.edgeFinset = #G.edgeFinset ∧
        ∑ w, G'.degree w ^ 2 < ∑ w, G.degree w ^ 2 := by
  have huv : u ≠ v := by rintro rfl; omega
  have hBA : #((G.neighborFinset v).erase u) < #((G.neighborFinset u).erase v) := by
    by_cases hadj : G.Adj u v
    · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr hadj.symm),
        Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr hadj),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
      have := hadj.symm.degree_pos_left; omega
    · rw [Finset.erase_eq_of_notMem (by simpa [G.mem_neighborFinset] using fun h => hadj h.symm),
        Finset.erase_eq_of_notMem (by simpa [G.mem_neighborFinset] using hadj),
        G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]; omega
  obtain ⟨x, hxA, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBA
  have hxv : x ≠ v := (Finset.mem_erase.mp hxA).1
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hxA).2
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have hnvx : ¬ G.Adj v x := fun hadj =>
    hxB (Finset.mem_erase.mpr ⟨hux_ne.symm, (G.mem_neighborFinset v x).mpr hadj⟩)
  let G₁ : SimpleGraph (Fin s) := G.deleteEdges ({s(u, x)} : Finset (Sym2 (Fin s)))
  let G' : SimpleGraph (Fin s) := G₁ ⊔ SimpleGraph.edge v x
  have hadj_iff (w y : Fin s) :
      G'.Adj w y ↔ (G.Adj w y ∧ s(w, y) ≠ s(u, x)) ∨ (s(w, y) = s(v, x) ∧ w ≠ y) := by
    simp [G', G₁, SimpleGraph.edge_adj]
  refine ⟨G', ?_, ?_⟩
  · have hmem : s(u, x) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hux)
    have hG1_card : #G₁.edgeFinset = #G.edgeFinset - 1 := by
      rw [G.edgeFinset_deleteEdges, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem]
    have h1_le : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(u, x), hmem⟩
    have hsup := SimpleGraph.card_edgeFinset_sup_edge (G := G₁)
      (fun h => hnvx (G.deleteEdges_le _ h)) hxv.symm
    rw [card_edgeFinset_congr _ _, hsup, hG1_card]; omega
  · have hdeg_u : G'.degree u = G.degree u - 1 := by
      have hnf : G'.neighborFinset u = (G.neighborFinset u).erase x := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hadj_iff]
        refine ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨fun hy => h2 (by rw [hy]), h1⟩)
          (fun ⟨h1, _⟩ => by rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all),
          fun ⟨hne, h1⟩ => Or.inl ⟨h1, fun h2 => by
            rcases Sym2.eq_iff.mp h2 with ⟨_, hy⟩ | ⟨hx', _⟩
            · exact hne hy
            · exact hux_ne hx'⟩⟩
      rw [← G'.card_neighborFinset_eq_degree, hnf,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u x).mpr hux),
        G.card_neighborFinset_eq_degree]
    have hdeg_v : G'.degree v = G.degree v + 1 := by
      have hnf : G'.neighborFinset v = insert x (G.neighborFinset v) := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj_iff]
        refine ⟨fun h => h.elim (fun ⟨h1, _⟩ => Or.inr h1)
          (fun ⟨h1, _⟩ => by rcases Sym2.eq_iff.mp h1 with ⟨_, hy⟩ | ⟨hvx, _⟩
                             · exact Or.inl hy
                             · exact absurd hvx.symm hxv),
          fun h => h.elim (fun hy => Or.inr ⟨by rw [hy], by rw [hy]; exact hxv.symm⟩)
            (fun h1 => Or.inl ⟨h1, fun h2 => by
              rcases Sym2.eq_iff.mp h2 with ⟨hvu, _⟩ | ⟨hvx, _⟩
              · exact huv hvu.symm
              · exact hxv hvx.symm⟩)⟩
      rw [← G'.card_neighborFinset_eq_degree, hnf,
        Finset.card_insert_of_notMem (by simpa [G.mem_neighborFinset] using hnvx),
        G.card_neighborFinset_eq_degree]
    have hdeg_x : G'.degree x = G.degree x := by
      have hnf : G'.neighborFinset x = insert v ((G.neighborFinset x).erase u) := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, hadj_iff]
        refine ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨fun hy => h2 (by rw [hy, Sym2.eq_swap]), h1⟩)
          (fun ⟨h1, _⟩ => by rcases Sym2.eq_iff.mp h1 with ⟨hxv', _⟩ | ⟨_, hy⟩
                             · exact absurd hxv' hxv
                             · exact Or.inl hy),
          fun h => h.elim (fun hy => Or.inr ⟨by rw [hy, Sym2.eq_swap], by rw [hy]; exact hxv⟩)
            (fun ⟨hne, h1⟩ => Or.inl ⟨h1, fun h2 => by
              rcases Sym2.eq_iff.mp h2 with ⟨hxu, _⟩ | ⟨_, hyu⟩
              · exact hux_ne hxu.symm
              · exact hne hyu⟩)⟩
      have hnotMem_v : v ∉ (G.neighborFinset x).erase u := fun hv =>
        hnvx ((G.mem_neighborFinset x v).mp (Finset.mem_erase.mp hv).2).symm
      have := hux.symm.degree_pos_left
      rw [← G'.card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnotMem_v,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux.symm),
        G.card_neighborFinset_eq_degree]; omega
    have hdeg_other : ∀ w, w ≠ u → w ≠ v → G'.degree w = G.degree w := fun w hwu hwv => by
      by_cases hwx : w = x
      · exact hwx ▸ hdeg_x
      · have hnf : G'.neighborFinset w = G.neighborFinset w := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, hadj_iff]
          refine ⟨fun h => h.elim (·.1)
            (fun ⟨h1, _⟩ => by rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all),
            fun h1 => Or.inl ⟨h1, fun h2 => by
              rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all⟩⟩
        rw [← G'.card_neighborFinset_eq_degree, hnf, G.card_neighborFinset_eq_degree]
    simp_rw [← SimpleGraph.ncard_neighborSet] at hdeg_u hdeg_v hdeg_other ⊢
    have hdeg' : (G.neighborSet v).ncard + 2 ≤ (G.neighborSet u).ncard := by
      simpa [SimpleGraph.ncard_neighborSet] using hdeg
    have hsq_lt : (G'.neighborSet u).ncard ^ 2 + (G'.neighborSet v).ncard ^ 2 <
        (G.neighborSet u).ncard ^ 2 + (G.neighborSet v).ncard ^ 2 := by
      rw [hdeg_u, hdeg_v]
      have hu_ne : (G.neighborSet u).ncard ≠ 0 := by
        rw [SimpleGraph.ncard_neighborSet]; exact hux.degree_pos_left.ne'
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hu_ne
      rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel]; rw [hk, Nat.succ_eq_add_one] at hdeg'
      have := Nat.mul_le_mul (by omega : (G.neighborSet v).ncard ≤ k) (by omega : (G.neighborSet v).ncard ≤ k)
      simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (G'.neighborSet w).ncard ^ 2 =
        ∑ w ∈ (Finset.univ.erase u).erase v, (G.neighborSet w).ncard ^ 2 :=
      Finset.sum_congr rfl fun w hw => by
        rw [hdeg_other w (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1 (Finset.mem_erase.mp hw).1]
    rw [sum_split_two huv (fun w => (G'.neighborSet w).ncard ^ 2),
      sum_split_two huv (fun w => (G.neighborSet w).ncard ^ 2), hrest]
    omega

private lemma vals_eq_quot_or_succ {s : ℕ} (hs : 1 ≤ s) (f : Fin s → ℕ)
    (hf : ∀ i j, f i ≤ f j + 1) :
    ∀ i, f i = (∑ j, f j) / s ∨ f i = (∑ j, f j) / s + 1 := by
  let D := ∑ j, f j; let q := D / s
  have hdiv : s * q + D % s = D := Nat.div_add_mod D s
  have hmod : D % s < s := Nat.mod_lt D hs
  intro i
  have hge : q ≤ f i := by
    by_contra! hlt
    have hsum_lt : ∑ j : Fin s, f j < ∑ _ : Fin s, q :=
      Finset.sum_lt_sum (fun j _ => by have := hf j i; omega) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    change D < s * q at hsum_lt; omega
  have hle : f i ≤ q + 1 := by
    by_contra! hgt
    have hsum_ge : ∑ _ : Fin s, (q + 1) ≤ ∑ j : Fin s, f j :=
      Finset.sum_le_sum fun j _ => by have := hf i j; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
    change s * (q + 1) ≤ D at hsum_ge; rw [Nat.mul_add, Nat.mul_one] at hsum_ge; omega
  change f i = q ∨ f i = q + 1; omega

private lemma exists_perm_of_sum_eq_of_sub_le_one {s : ℕ} (hs : 1 ≤ s) (g d : Fin s → ℕ)
    (hsum : ∑ i, g i = ∑ i, d i)
    (hg : ∀ i j, g i ≤ g j + 1) (hd : ∀ i j, d i ≤ d j + 1) :
    ∃ σ : Equiv.Perm (Fin s), ∀ i, g (σ i) = d i := by
  classical
  let q := (∑ i, d i) / s
  have hg_vals : ∀ i, g i = q ∨ g i = q + 1 := by simpa [q, hsum] using vals_eq_quot_or_succ hs g hg
  have hd_vals : ∀ i, d i = q ∨ d i = q + 1 := vals_eq_quot_or_succ hs d hd
  let A : Finset (Fin s) := Finset.univ.filter fun i => g i = q + 1
  let B : Finset (Fin s) := Finset.univ.filter fun i => d i = q + 1
  have sum_eq_card (f : Fin s → ℕ) (hf : ∀ i, f i = q ∨ f i = q + 1) :
      ∑ i, f i = s * q + #(Finset.univ.filter fun i => f i = q + 1) := by
    rw [Finset.sum_congr rfl fun i _ => show f i = q + if f i = q + 1 then 1 else 0 by
      rcases hf i with h | h <;> simp [h], Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.card_filter]
  have hAB : #A = #B := by
    have h1 := sum_eq_card g hg_vals; have h2 := sum_eq_card d hd_vals
    change ∑ i, g i = s * q + #A at h1; change ∑ i, d i = s * q + #B at h2; omega
  let e₁ : { i : Fin s // i ∈ B } ≃ { i : Fin s // i ∈ A } :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hAB])
  let e₂ : { i : Fin s // i ∉ B } ≃ { i : Fin s // i ∉ A } :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, Fintype.card_coe, hAB])
  let σ : Equiv.Perm (Fin s) :=
    (Equiv.sumCompl (· ∈ B)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ A)))
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ B
  · have hσA : σ i ∈ A := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    have := (Finset.mem_filter.mp hσA).2; have := (Finset.mem_filter.mp hi).2; omega
  · have hσA : σ i ∉ A := by
      simpa [σ, Equiv.sumCompl_symm_apply_of_neg hi] using (e₂ ⟨i, hi⟩).2
    have hg0 : g (σ i) = q := (hg_vals (σ i)).resolve_right fun h =>
      hσA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hd0 : d i = q := (hd_vals i).resolve_right fun h =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    omega

open Classical in
/-- **Lemma 3** (`lem:regular`, Almost-regular realization). Let `d : Fin s → ℕ` be a degree
sequence on `s ≥ 1` vertices with `0 ≤ d i ≤ s - 1`, `|d i - d j| ≤ 1` for all `i, j`, and
even sum `∑ i, d i`. Then there exists a simple graph on `Fin s` realizing `d`. -/
theorem exists_degree_eq_of_sub_le_one {s : ℕ} (hs : 1 ≤ s) (d : Fin s → ℕ)
    (hle : ∀ i, d i ≤ s - 1) (hdiff : ∀ i j, d i ≤ d j + 1)
    (heven : Even (∑ i, d i)) :
    ∃ G : SimpleGraph (Fin s), ∀ i, G.degree i = d i := by
  let K : SimpleGraph (Fin s) := ⊤
  have hD_le : ∑ i, d i ≤ 2 * #K.edgeFinset :=
    K.sum_degrees_eq_twice_card_edges ▸ Finset.sum_le_sum fun i _ => by
      simpa [K, complete_graph_degree] using hle i
  obtain ⟨m, hm_sum⟩ := heven
  obtain ⟨E, hEK, hEcard⟩ := Finset.exists_subset_card_eq (by omega : m ≤ #K.edgeFinset)
  let G₀ : SimpleGraph (Fin s) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin s)))
  have hG0_card : #G₀.edgeFinset = m := by
    have hdisj : Disjoint (E : Set (Sym2 (Fin s))) Sym2.diagSet :=
      Set.disjoint_left.mpr fun _ he => K.not_isDiag_of_mem_edgeFinset (hEK he)
    have hset : G₀.edgeFinset = E := Finset.coe_injective (by
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left])
    rw [card_edgeFinset_congr _ _, hset, hEcard]
  have hP_ne : ∃ k, ∃ G : SimpleGraph (Fin s), #G.edgeFinset = m ∧ ∑ v, G.degree v ^ 2 = k :=
    ⟨∑ v, G₀.degree v ^ 2, G₀, (card_edgeFinset_congr _ _).trans hG0_card,
      Finset.sum_congr rfl fun _ _ => congrArg (· ^ 2) (degree_congr _ _)⟩
  obtain ⟨G, hG_card, hG_min⟩ := Nat.find_spec hP_ne
  have hG_diff : ∀ u v : Fin s, G.degree u ≤ G.degree v + 1 := fun u v => by
    by_contra! hlt
    obtain ⟨G', hG'_card, hG'_lt⟩ := switch_degree_sq_lt G (by omega : G.degree v + 2 ≤ G.degree u)
    exact Nat.find_min hP_ne (hG_min ▸ hG'_lt) ⟨G', hG'_card.trans hG_card, rfl⟩
  have hG_sum : ∑ i, G.degree i = ∑ i, d i := by
    rw [G.sum_degrees_eq_twice_card_edges, hG_card, hm_sum]; omega
  obtain ⟨σ, hσ⟩ := exists_perm_of_sum_eq_of_sub_le_one hs (fun i => G.degree i) d hG_sum hG_diff hdiff
  refine ⟨G.comap σ, fun i => ?_⟩
  have hiso := ((SimpleGraph.Iso.comap σ G).degree_eq i).symm
  rw [SimpleGraph.Iso.comap_apply] at hiso
  exact (degree_congr _ _).trans (hiso.trans ((degree_congr _ _).trans (hσ i)))

end SimpleGraph
