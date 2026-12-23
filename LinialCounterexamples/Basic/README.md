# General Graph Theory Infrastructure (`Basic/`)

General results in `LinialCounterexamples.Basic` use Mathlib's namespaces and depend only on
Mathlib, so they can be contributed directly to Mathlib:

| Module | Contents | Mathlib destination |
| --- | --- | --- |
| [`Combinatorics/SimpleGraph/AlmostRegular.lean`](Combinatorics/SimpleGraph/AlmostRegular.lean) | Realization of degree sequences in `[0, s - 1]` with `\|d i - d j\| ≤ 1` and even sum ([`SimpleGraph.exists_degree_eq_of_sub_le_one`](Combinatorics/SimpleGraph/AlmostRegular.lean#L311)) | `Mathlib.Combinatorics.SimpleGraph.DegreeSequence` / `Finite` |
| [`Combinatorics/SimpleGraph/Multigraph.lean`](Combinatorics/SimpleGraph/Multigraph.lean) | Finite loopless multigraphs ([`SimpleGraph.LooplessMultigraph`](Combinatorics/SimpleGraph/Multigraph.lean#L24)), regularity, connectedness, dipoles, cycle and cubic prism families | `Mathlib.Combinatorics.SimpleGraph.Multigraph` |
