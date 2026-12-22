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

open Classical in
private lemma switch_degree_sq_lt {s : ℕ} (G : SimpleGraph (Fin s)) {u v : Fin s}
    (hdeg : G.degree v + 2 ≤ G.degree u) :
    ∃ G' : SimpleGraph (Fin s),
      #G'.edgeFinset = #G.edgeFinset ∧
        ∑ w, G'.degree w ^ 2 < ∑ w, G.degree w ^ 2 := by
  have huv : u ≠ v := by
    rintro rfl
    omega
  let A : Finset (Fin s) := (G.neighborFinset u).erase v
  let B : Finset (Fin s) := (G.neighborFinset v).erase u
  have hBA : #B < #A := by
    by_cases hadj : G.Adj u v
    · have hu_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
      have hv_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
      have hA : #A = G.degree u - 1 := by
        simpa [A, G.card_neighborFinset_eq_degree] using Finset.card_erase_of_mem hu_mem
      have hB : #B = G.degree v - 1 := by
        simpa [B, G.card_neighborFinset_eq_degree] using Finset.card_erase_of_mem hv_mem
      have hpos : 1 ≤ G.degree v := hadj.symm.degree_pos_left
      omega
    · have hu_notMem : v ∉ G.neighborFinset u := by simpa [G.mem_neighborFinset] using hadj
      have hv_notMem : u ∉ G.neighborFinset v := by
        simpa [G.mem_neighborFinset] using fun h => hadj h.symm
      have hA : #A = G.degree u := by
        dsimp [A]
        rw [Finset.erase_eq_of_notMem hu_notMem, G.card_neighborFinset_eq_degree]
      have hB : #B = G.degree v := by
        dsimp [B]
        rw [Finset.erase_eq_of_notMem hv_notMem, G.card_neighborFinset_eq_degree]
      omega
  obtain ⟨x, hxA, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBA
  have hxv : x ≠ v := (Finset.mem_erase.mp hxA).1
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hxA).2
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have hnvx : ¬ G.Adj v x := by
    intro hadj
    exact hxB (Finset.mem_erase.mpr ⟨hux_ne.symm, (G.mem_neighborFinset v x).mpr hadj⟩)
  let G₁ : SimpleGraph (Fin s) := G.deleteEdges ({s(u, x)} : Finset (Sym2 (Fin s)))
  let G' : SimpleGraph (Fin s) := G₁ ⊔ SimpleGraph.edge v x
  refine ⟨G', ?_, ?_⟩
  · have hmem : s(u, x) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hux)
    have hG1_card : #G₁.edgeFinset = #G.edgeFinset - 1 := by
      rw [G.edgeFinset_deleteEdges ({s(u, x)} : Finset (Sym2 (Fin s))),
        Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hmem]
    have h1_le : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(u, x), hmem⟩
    have hnG1vx : ¬ G₁.Adj v x := fun h => hnvx (G.deleteEdges_le _ h)
    have hsup := SimpleGraph.card_edgeFinset_sup_edge (G := G₁) hnG1vx hxv.symm
    rw [card_edgeFinset_congr _ _]
    rw [hsup, hG1_card]
    omega
  · have hdeg_u : G'.degree u = G.degree u - 1 := by
      have hnf : G'.neighborFinset u = (G.neighborFinset u).erase x := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, ne_eq, G', G₁,
          SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
          Finset.mem_singleton, SimpleGraph.edge_adj]
        constructor
        · rintro (⟨hadj, hne⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩)
          · exact ⟨fun h => hne (by rw [h]), hadj⟩
          · exact False.elim (huv rfl)
          · exact False.elim (hux_ne rfl)
        · rintro ⟨hne, hadj⟩
          exact Or.inl ⟨hadj, fun h => hne (Sym2.congr_right.mp h)⟩
      rw [← G'.card_neighborFinset_eq_degree, hnf,
        Finset.card_erase_of_mem ((G.mem_neighborFinset u x).mpr hux),
        G.card_neighborFinset_eq_degree]
    have hdeg_v : G'.degree v = G.degree v + 1 := by
      have hnf : G'.neighborFinset v = insert x (G.neighborFinset v) := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, G', G₁,
          SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
          Finset.mem_singleton, SimpleGraph.edge_adj]
        constructor
        · rintro (⟨hadj, _⟩ | ⟨⟨_, rfl⟩ | ⟨hvx, _⟩, -⟩)
          · exact Or.inr hadj
          · exact Or.inl rfl
          · exact False.elim (hxv hvx.symm)
        · rintro (rfl | hadj)
          · exact Or.inr ⟨Or.inl (by simp), hxv.symm⟩
          · refine Or.inl ⟨hadj, fun h => ?_⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨hvu, _⟩ | ⟨hvx, _⟩
            · exact huv hvu.symm
            · exact hxv hvx.symm
      rw [← G'.card_neighborFinset_eq_degree, hnf,
        Finset.card_insert_of_notMem (by simpa [G.mem_neighborFinset] using hnvx),
        G.card_neighborFinset_eq_degree]
    have hdeg_x : G'.degree x = G.degree x := by
      have hnf : G'.neighborFinset x = insert v ((G.neighborFinset x).erase u) := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, ne_eq,
          G', G₁, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
          Finset.mem_singleton, SimpleGraph.edge_adj]
        constructor
        · rintro (⟨hadj, hne⟩ | ⟨⟨hxv', _⟩ | ⟨_, rfl⟩, -⟩)
          · refine Or.inr ⟨fun h => hne ?_, hadj⟩
            rw [h, Sym2.eq_swap]
          · exact False.elim (hxv hxv')
          · exact Or.inl rfl
        · rintro (rfl | ⟨hne, hadj⟩)
          · exact Or.inr ⟨Or.inr (by simp), hxv⟩
          · refine Or.inl ⟨hadj, fun h => hne ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨hxy, _⟩ | ⟨_, hyu⟩
            · exact False.elim (hux_ne hxy.symm)
            · exact hyu
      have hmem_u : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hux.symm
      have hnotMem_v : v ∉ (G.neighborFinset x).erase u := by
        intro hv
        exact hnvx ((G.mem_neighborFinset x v).mp (Finset.mem_erase.mp hv).2).symm
      have hpos_x : 1 ≤ G.degree x := hux.symm.degree_pos_left
      rw [← G'.card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnotMem_v,
        Finset.card_erase_of_mem hmem_u, G.card_neighborFinset_eq_degree]
      omega
    have hdeg_other : ∀ w, w ≠ u → w ≠ v → G'.degree w = G.degree w := by
      intro w hwu hwv
      by_cases hwx : w = x
      · exact hwx ▸ hdeg_x
      · have hnf : G'.neighborFinset w = G.neighborFinset w := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, G', G₁, SimpleGraph.sup_adj,
            SimpleGraph.deleteEdges_adj, Finset.mem_coe, Finset.mem_singleton,
            SimpleGraph.edge_adj]
          constructor
          · rintro (⟨hadj, _⟩ | ⟨⟨hwv', _⟩ | ⟨hwx', _⟩, -⟩)
            · exact hadj
            · exact False.elim (hwv hwv')
            · exact False.elim (hwx hwx')
          · intro hadj
            refine Or.inl ⟨hadj, fun h => ?_⟩
            have hw_mem : w ∈ s(u, x) := h ▸ Sym2.mem_mk_left w y
            rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
            · exact hwu rfl
            · exact hwx rfl
        rw [← G'.card_neighborFinset_eq_degree, hnf, G.card_neighborFinset_eq_degree]
    simp_rw [← SimpleGraph.ncard_neighborSet] at hdeg_u hdeg_v hdeg_other ⊢
    have hdeg' : (G.neighborSet v).ncard + 2 ≤ (G.neighborSet u).ncard := by
      rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
      exact hdeg
    have hsq_lt :
        (G'.neighborSet u).ncard ^ 2 + (G'.neighborSet v).ncard ^ 2 <
          (G.neighborSet u).ncard ^ 2 + (G.neighborSet v).ncard ^ 2 := by
      rw [hdeg_u, hdeg_v]
      obtain ⟨k, hk⟩ : ∃ k, (G.neighborSet u).ncard = k + 1 :=
        ⟨(G.neighborSet u).ncard - 1, by
          have : 1 ≤ (G.neighborSet u).ncard := by
            rw [SimpleGraph.ncard_neighborSet]
            exact hux.degree_pos_left
          omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel, sq]
      have h1 :
          ((G.neighborSet v).ncard + 1) * ((G.neighborSet v).ncard + 1) =
            (G.neighborSet v).ncard * (G.neighborSet v).ncard +
              2 * (G.neighborSet v).ncard + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      rw [h1, h2]
      omega
    have hsplit_G' :
        ∑ w, (G'.neighborSet w).ncard ^ 2 =
          (G'.neighborSet u).ncard ^ 2 + (G'.neighborSet v).ncard ^ 2 +
            ∑ w ∈ (Finset.univ.erase u).erase v, (G'.neighborSet w).ncard ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      omega
    have hsplit_G :
        ∑ w, (G.neighborSet w).ncard ^ 2 =
          (G.neighborSet u).ncard ^ 2 + (G.neighborSet v).ncard ^ 2 +
            ∑ w ∈ (Finset.univ.erase u).erase v, (G.neighborSet w).ncard ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      omega
    have hrest :
        ∑ w ∈ (Finset.univ.erase u).erase v, (G'.neighborSet w).ncard ^ 2 =
          ∑ w ∈ (Finset.univ.erase u).erase v, (G.neighborSet w).ncard ^ 2 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw1 : w ≠ v := (Finset.mem_erase.mp hw).1
      have hw2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      rw [hdeg_other w hw2 hw1]
    rw [hsplit_G', hsplit_G, hrest]
    omega

private lemma vals_eq_quot_or_succ {s : ℕ} (hs : 1 ≤ s) (f : Fin s → ℕ)
    (hf : ∀ i j, f i ≤ f j + 1) :
    ∀ i, f i = (∑ j, f j) / s ∨ f i = (∑ j, f j) / s + 1 := by
  let D := ∑ j, f j
  let q := D / s
  have hdiv : s * q + D % s = D := Nat.div_add_mod D s
  have hmod : D % s < s := Nat.mod_lt D hs
  intro i
  change f i = q ∨ f i = q + 1
  have hge : q ≤ f i := by
    by_contra! hlt
    have hsum_lt : ∑ j : Fin s, f j < ∑ _ : Fin s, q := by
      refine Finset.sum_lt_sum (fun j _ => by have := hf j i; omega) ⟨i, Finset.mem_univ i, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    change D < s * q at hsum_lt
    omega
  have hle : f i ≤ q + 1 := by
    by_contra! hgt
    have hsum_ge : ∑ _ : Fin s, (q + 1) ≤ ∑ j : Fin s, f j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hf i j
      omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
    change s * (q + 1) ≤ D at hsum_ge
    rw [Nat.mul_add, Nat.mul_one] at hsum_ge
    omega
  omega

private lemma exists_perm_of_sum_eq_of_sub_le_one {s : ℕ} (hs : 1 ≤ s) (g d : Fin s → ℕ)
    (hsum : ∑ i, g i = ∑ i, d i)
    (hg : ∀ i j, g i ≤ g j + 1) (hd : ∀ i j, d i ≤ d j + 1) :
    ∃ σ : Equiv.Perm (Fin s), ∀ i, g (σ i) = d i := by
  classical
  let D := ∑ i, d i
  let q := D / s
  have hg_vals : ∀ i, g i = q ∨ g i = q + 1 := by
    simpa [D, q, hsum] using vals_eq_quot_or_succ hs g hg
  have hd_vals : ∀ i, d i = q ∨ d i = q + 1 :=
    vals_eq_quot_or_succ hs d hd
  let A : Finset (Fin s) := Finset.univ.filter fun i => g i = q + 1
  let B : Finset (Fin s) := Finset.univ.filter fun i => d i = q + 1
  have sum_eq_card (f : Fin s → ℕ) (hf : ∀ i, f i = q ∨ f i = q + 1) :
      ∑ i, f i = s * q + #(Finset.univ.filter fun i => f i = q + 1) := by
    have hpt : ∀ i : Fin s, f i = q + if f i = q + 1 then 1 else 0 := by
      intro i
      rcases hf i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.card_filter]
  have hAB : #A = #B := by
    have h1 := sum_eq_card g hg_vals
    have h2 := sum_eq_card d hd_vals
    change ∑ i, g i = s * q + #A at h1
    change ∑ i, d i = s * q + #B at h2
    omega
  have hcard_pos : Fintype.card { i : Fin s // i ∈ B } = Fintype.card { i : Fin s // i ∈ A } := by
    simp [Fintype.card_coe, hAB]
  have hcard_neg : Fintype.card { i : Fin s // i ∉ B } = Fintype.card { i : Fin s // i ∉ A } := by
    have hB := Fintype.card_congr (Equiv.sumCompl (· ∈ B))
    have hA := Fintype.card_congr (Equiv.sumCompl (· ∈ A))
    rw [Fintype.card_sum] at hB hA
    omega
  let e₁ : { i : Fin s // i ∈ B } ≃ { i : Fin s // i ∈ A } := Fintype.equivOfCardEq hcard_pos
  let e₂ : { i : Fin s // i ∉ B } ≃ { i : Fin s // i ∉ A } := Fintype.equivOfCardEq hcard_neg
  let σ : Equiv.Perm (Fin s) :=
    (Equiv.sumCompl (· ∈ B)).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ A)))
  refine ⟨σ, fun i => ?_⟩
  by_cases hi : i ∈ B
  · have hσ : σ i = (e₁ ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    have hσA : σ i ∈ A := hσ ▸ (e₁ ⟨i, hi⟩).2
    have hg1 : g (σ i) = q + 1 := (Finset.mem_filter.mp hσA).2
    have hd1 : d i = q + 1 := (Finset.mem_filter.mp hi).2
    omega
  · have hσ : σ i = (e₂ ⟨i, hi⟩).1 := by
      simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
    have hσA : σ i ∉ A := hσ ▸ (e₂ ⟨i, hi⟩).2
    have hg0 : g (σ i) = q := by
      rcases hg_vals (σ i) with h | h
      · exact h
      · exact False.elim (hσA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hd0 : d i = q := by
      rcases hd_vals i with h | h
      · exact h
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    omega

open Classical in
/-- **Lemma 3** (`lem:regular`, Almost-regular realization). Let `d : Fin s → ℕ` be a degree
sequence on `s ≥ 1` vertices with `0 ≤ d i ≤ s - 1`, `|d i - d j| ≤ 1` for all `i, j`, and
even sum `∑ i, d i`. Then there exists a simple graph on `Fin s` realizing `d`. -/
theorem exists_degree_eq_of_sub_le_one {s : ℕ} (hs : 1 ≤ s) (d : Fin s → ℕ)
    (hle : ∀ i, d i ≤ s - 1) (hdiff : ∀ i j, d i ≤ d j + 1)
    (heven : Even (∑ i, d i)) :
    ∃ G : SimpleGraph (Fin s), ∀ i, G.degree i = d i := by
  let D : ℕ := ∑ i, d i
  let K : SimpleGraph (Fin s) := ⊤
  have hK_sum : ∑ i, K.degree i = 2 * #K.edgeFinset := K.sum_degrees_eq_twice_card_edges
  have hD_le : D ≤ 2 * #K.edgeFinset := by
    rw [← hK_sum]
    exact Finset.sum_le_sum fun i _ => by simpa [K, complete_graph_degree] using hle i
  obtain ⟨m, hm_sum⟩ := heven
  have hm_eq : D / 2 = m := by
    dsimp [D]
    rw [hm_sum]
    omega
  have hm_le : m ≤ #K.edgeFinset := by omega
  obtain ⟨E, hEK, hEcard⟩ := Finset.exists_subset_card_eq hm_le
  have hG0 : ∃ G₀ : SimpleGraph (Fin s), #G₀.edgeFinset = m := by
    refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin s))), ?_⟩
    have hdisj : Disjoint (E : Set (Sym2 (Fin s))) Sym2.diagSet := by
      rw [Set.disjoint_left]
      intro e he hdiag
      exact K.not_isDiag_of_mem_edgeFinset (hEK he) hdiag
    have hset :
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin s)))).edgeFinset = E := by
      apply Finset.coe_injective
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
    rw [card_edgeFinset_congr _ _, hset, hEcard]
  obtain ⟨G₀, hG0_card⟩ := hG0
  let P : ℕ → Prop := fun k => ∃ G : SimpleGraph (Fin s), #G.edgeFinset = m ∧ ∑ v, G.degree v ^ 2 = k
  have hP_nonempty : ∃ k, P k := ⟨∑ v, G₀.degree v ^ 2, G₀, hG0_card, rfl⟩
  obtain ⟨G, hG_card, hG_min⟩ := Nat.find_spec hP_nonempty
  have hG_diff : ∀ u v : Fin s, G.degree u ≤ G.degree v + 1 := by
    intro u v
    by_contra! hlt
    obtain ⟨G', hG'_card, hG'_lt⟩ := switch_degree_sq_lt G (by omega : G.degree v + 2 ≤ G.degree u)
    rw [hG_min] at hG'_lt
    exact Nat.find_min hP_nonempty hG'_lt ⟨G', hG'_card.trans hG_card, rfl⟩
  have hG_sum : ∑ i, G.degree i = D := by
    rw [G.sum_degrees_eq_twice_card_edges, hG_card]
    omega
  obtain ⟨σ, hσ⟩ := exists_perm_of_sum_eq_of_sub_le_one hs (fun i => G.degree i) d hG_sum hG_diff hdiff
  refine ⟨G.comap σ, fun i => ?_⟩
  have hiso := ((SimpleGraph.Iso.comap σ G).degree_eq i).symm
  rw [SimpleGraph.Iso.comap_apply] at hiso
  exact (degree_congr _ _).trans (hiso.trans ((degree_congr _ _).trans (hσ i)))

end SimpleGraph
