module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin

/-! # Almost-regular degree sequence realization

General graph theory results for realizing degree sequences whose values lie in `[0, s - 1]`,
differ by at most `1`, and have even sum (**Lemma 3**, `lem:regular`).
-/

@[expose] public section

namespace SimpleGraph

open Finset

open Classical in
/-- **Lemma 3** (`lem:regular`, Almost-regular realization). Let `d : Fin s → ℕ` be a degree
sequence on `s ≥ 1` vertices with `0 ≤ d i ≤ s - 1`, `|d i - d j| ≤ 1` for all `i, j`, and
even sum `∑ i, d i`. Then there exists a simple graph on `Fin s` realizing `d`. -/
theorem exists_degree_eq_of_sub_le_one {s : ℕ} (hs : 1 ≤ s) (d : Fin s → ℕ)
    (hle : ∀ i, d i ≤ s - 1) (hdiff : ∀ i j, d i ≤ d j + 1)
    (heven : Even (∑ i, d i)) :
    ∃ G : SimpleGraph (Fin s), ∀ i, G.degree i = d i := by
  sorry

end SimpleGraph
