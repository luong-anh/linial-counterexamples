# Explicit Counterexamples to Linial's Conjecture for All δ ≥ 9

Formalization of the deterministic constructions disproving Linial's many-leaf spanning tree
conjecture for every minimum degree $\delta \ge 9$ from the unpublished internal manuscript
[`paper/manuscript.tex`](../../paper/manuscript.tex)
([PDF](../../paper/manuscript.pdf), dated `December 22, 2026`). The manuscript was
never previously posted or published elsewhere (making this repository the first public
presentation of the results); its constructions, informal proofs, and text were generated primarily
by AI under the direction of Anh Luong in December 2026 prior to the logged `2026-12-22` Lean
formalization sessions.

## 1. Definitions and statements

All graphs in the formalization are finite, undirected, simple graphs (`SimpleGraph V` on a
`Fintype V`) indexed from `0` via `Fin n` where fixed vertex counts appear. All definitions shared
with the Palomar statement of record live identically in [`LinialCounterexamples/Defs.lean`](../../LinialCounterexamples/Defs.lean) and
[`palomar/LinialCounterexamples/Challenge.lean`](../../palomar/LinialCounterexamples/Challenge.lean), verified by [`scripts/sync_challenge_defs.py`](../../scripts/sync_challenge_defs.py).

### Core definitions

| Concept | Paper notation | Lean name | Definition |
| --- | --- | --- | --- |
| Leaf of a tree | — | [`IsLeaf`](../../palomar/LinialCounterexamples/Challenge.lean#L47) | Unique neighbor in `T` |
| Leaf count | — | [`leafCount`](../../palomar/LinialCounterexamples/Challenge.lean#L52) | Cardinality of `Finset.univ.filter (IsLeaf T)` |
| Max leaf number | $L_{\max}(G)$ | [`maxLeaves`](../../palomar/LinialCounterexamples/Challenge.lean#L57) | `sSup` of `leafCount T` over spanning trees `T ≤ G` |
| Connected dominating set | — | [`IsConnectedDominatingSet`](../../palomar/LinialCounterexamples/Challenge.lean#L62) | `(G.induce C).Connected` and every vertex in `C` or adjacent to `C` |
| Connected domination number | $\gamma_c(G)$ | [`connectedDomNumber`](../../palomar/LinialCounterexamples/Challenge.lean#L67) | `sInf` of `C.ncard` over connected dominating sets `C` |
| Extremal leaf bound | $l(n, \delta)$ | [`linialMaxLeaf`](../../palomar/LinialCounterexamples/Challenge.lean#L74) | `sSup` of lower bounds holding for all connected `G : SimpleGraph (Fin n)` with `δ ≤ G.minDegree` |
| Linial's conjecture | $l(n, \delta) \ge \frac{\delta-2}{\delta+1}n + c_\delta$ | [`LinialConjectureFor`](../../palomar/LinialCounterexamples/Challenge.lean#L79) | Exists `c : ℝ` with `((δ - 2)/(δ + 1)) * n + c ≤ linialMaxLeaf n δ` for all `n > δ` |
| Clique-block width | $w_0$ | [`LinialCounterexamples.w0`](../../palomar/LinialCounterexamples/Challenge.lean#L84) | `Nat.ceil ((3 + Real.sqrt (4 * δ + 1)) / 2)` |
| Regular clique width | $w_{\mathrm{reg}}$ | [`wReg`](../../palomar/LinialCounterexamples/Challenge.lean#L89) | `w0 δ` if `Even (δ * (δ + w0 δ))`, else `w0 δ + 1` |
| Realized block parameters | — | [`RealizesBlockParams`](../../palomar/LinialCounterexamples/Challenge.lean#L96) | Connected `G` on `L * m` vertices, `minDegree = δ`, `connectedDomNumber = b * L - 2`, `maxLeaves = (1 - b/m) * (L * m) + 2` |
| Rooted CDS number | $\gamma_c(H; a)$ | [`rootedConnectedDomNumber`](../../LinialCounterexamples/Structural/RootedDomination.lean#L17) | Minimum `C.ncard` of a CDS `C` containing root `a` |
| Wiring block | $(P, S, W)$ | [`WiringBlock`](../../LinialCounterexamples/Structural/Wiring.lean#L22) | Partitioned connected graph with clique portals `P` complete to `S` and nonadjacent to `W` |
| Multigraph wiring | $G_T$ | [`wiredGraph`](../../LinialCounterexamples/Structural/Wiring.lean#L69) | Replaces vertices of a connected loopless multigraph `T` ([`SimpleGraph.LooplessMultigraph`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/Multigraph.lean#L24)) with copies of `B` via portal incidence bijections |
| Missed-set block | — | [`missedSetBlock`](../../LinialCounterexamples/Structural/MissedSet.lean#L40) | Block with `Hᶜ` on `W`, `y ∈ S` adjacent to `j ∈ W` iff `y ∉ M j`, and `G_S` on `S` |
| Attachment block | — | [`attachmentBlock`](../../LinialCounterexamples/Gadget/Attachment.lean#L32) | Block attaching `(W, a)` to `K_δ = P ∪ S` via complete edges between `a` and `S` |

### Baseline checks and representation bridges

To ensure `sSup`/`sInf` definitions ([`maxLeaves`](../../palomar/LinialCounterexamples/Challenge.lean#L57), [`connectedDomNumber`](../../palomar/LinialCounterexamples/Challenge.lean#L67), [`linialMaxLeaf`](../../palomar/LinialCounterexamples/Challenge.lean#L74)) and
`Real.sqrt` rounding ([`LinialCounterexamples.w0`](../../palomar/LinialCounterexamples/Challenge.lean#L84), [`wReg`](../../palomar/LinialCounterexamples/Challenge.lean#L89)) match standard mathematical conventions
without degenerate edge cases, [`LinialCounterexamples.Challenge`](../../palomar/LinialCounterexamples/Challenge.lean) includes nine compared theorems
verified in [`LinialCounterexamples.Solution`](../../palomar/LinialCounterexamples/Solution.lean):

- [`LinialCounterexamplesChallenge.connectedDomNumber_completeGraph`](../../palomar/LinialCounterexamples/Challenge.lean#L111) (`1 ≤ n → γ_c(K_n) = 1`) and
  [`LinialCounterexamplesChallenge.maxLeaves_completeGraph`](../../palomar/LinialCounterexamples/Challenge.lean#L115) (`3 ≤ n → L_max(K_n) = n - 1`);
- [`LinialCounterexamplesChallenge.connectedDomNumber_cycleGraph`](../../palomar/LinialCounterexamples/Challenge.lean#L119) (`3 ≤ n → γ_c(C_n) = n - 2`) and
  [`LinialCounterexamplesChallenge.maxLeaves_cycleGraph`](../../palomar/LinialCounterexamples/Challenge.lean#L123) (`3 ≤ n → L_max(C_n) = 2`);
- [`LinialCounterexamplesChallenge.linialMaxLeaf_four_three`](../../palomar/LinialCounterexamples/Challenge.lean#L127) (`l(4, 3) = 3`),
  [`LinialCounterexamplesChallenge.w0_twelve`](../../palomar/LinialCounterexamples/Challenge.lean#L130) (`w_0(12) = 5`), and
  [`LinialCounterexamplesChallenge.wReg_nineteen`](../../palomar/LinialCounterexamples/Challenge.lean#L133) (`w_reg(19) = 7`);
- [`LinialCounterexamplesChallenge.maxLeaves_eq_sub_connectedDomNumber`](../../palomar/LinialCounterexamples/Challenge.lean#L136) and
  [`LinialCounterexamplesChallenge.linialConjectureFor_iff_connectedDomNumber`](../../palomar/LinialCounterexamples/Challenge.lean#L142).

Three Section 1 results convert spanning-tree leaf maximization into connected domination and give
the refutation criterion:

- [`LinialCounterexamplesChallenge.maxLeaves_eq_sub_connectedDomNumber`](../../palomar/LinialCounterexamples/Challenge.lean#L136): for every connected graph
  `G` on at least 3 vertices, `maxLeaves G = Fintype.card V - connectedDomNumber G`.
- [`LinialCounterexamplesChallenge.linialConjectureFor_iff_connectedDomNumber`](../../palomar/LinialCounterexamples/Challenge.lean#L142): for every
  `δ ≥ 3`, `LinialConjectureFor δ` is equivalent to the existence of `c : ℝ` such that
  `connectedDomNumber G ≤ 3 / (δ + 1) * n - c` for all admissible `n`-vertex graphs `G` (`n > δ`).
- [`not_linialConjectureFor_of_family`](../../LinialCounterexamples/Introduction.lean#L474): any infinite family at `L * m` vertices with
  `γ_c(G) ≥ b * L - 2` and `b / m > 3 / (δ + 1)` refutes `LinialConjectureFor δ`.

### Main results and parameter families

| Target | Lean theorem | Statement |
| --- | --- | --- |
| Main refutation (`δ ≥ 9`) | [`LinialCounterexamplesChallenge.linial_conjecture_fails`](../../palomar/LinialCounterexamples/Challenge.lean#L201) | `¬ LinialConjectureFor δ` for all `9 ≤ δ` |
| Unified construction (`δ ≥ 9`) | [`LinialCounterexamplesChallenge.theorem1`](../../palomar/LinialCounterexamples/Challenge.lean#L155) | Existence of `b, m > 0` with `b/m > 3/(δ+1)` and `RealizesBlockParams δ b m L G` for all `L ≥ 2` (even `L` for `δ ∈ {9, 13, 15, 17}`), `δ`-regular when `δ ≠ 11` |
| Clique family (`δ ∈ {12, 16}` or `δ ≥ 18`) | [`LinialCounterexamplesChallenge.theorem1_part1`](../../palomar/LinialCounterexamples/Challenge.lean#L166) | Parameters `(4, δ + w0 δ)` (`minDegree = δ`) and `(4, δ + wReg δ)` (`δ`-regular) for all `L ≥ 2` |
| Covering + `δ = 15` (`δ ∈ {10, 13, 14, 15, 17}`) | [`LinialCounterexamplesChallenge.theorem1_part2`](../../palomar/LinialCounterexamples/Challenge.lean#L177) | Regular parameters `(5, 18)`, `(5, 23)` (even `L`), `(5, 24)`, `(4, 21)` (even `L`), `(5, 29)` (even `L`) |
| Attachment gadgets (`δ = 9, 11`) | [`LinialCounterexamplesChallenge.theorem1_part3`](../../palomar/LinialCounterexamples/Challenge.lean#L193) | Regular `(7, 23)` for `δ = 9` (even `L`) and min-degree `(8, 31)` for `δ = 11` (all `L ≥ 2`) |
| Section 1 concrete example | [`delta9_example`](../../LinialCounterexamples/Main.lean#L119) | For `2 ≤ L` with `Even L`, explicit 9-regular family at `n = 23 * L` with `maxLeaves G = 16 * L + 2` and `16/23 < 7/10` |
| Table 2 asymptotic inequalities | [`table2_bounds`](../../LinialCounterexamples/Main.lean#L131) | Exact rational comparisons `1 - b/m < (δ - 2)/(δ + 1)` across `9 ≤ δ ≤ 18` |
| Section 6 Remark 8 (`3 ≤ δ`) | [`remark6_small_degrees`](../../LinialCounterexamples/Main.lean#L149) | For `3 ≤ δ` and connected `(W, a)` with `deg_W(a) = 2` and nonroot degrees `≥ δ`, slope equivalence `↔ γ_c(W; a) > (3\|V_W\| - 3)/(δ + 1)` and refutation `¬ LinialConjectureFor δ` |

In Section 6, [`table2_bounds`](../../LinialCounterexamples/Main.lean#L131) covers every exact asymptotic upper-bound vs. Linial-target inequality
for `9 ≤ δ ≤ 18`; Jahanbekam's numerical lower-bound column from Table 2 is omitted by project scope.

### Generalizations proved in Lean beyond the manuscript text

- [`lemma2_wiring`](../../LinialCounterexamples/Structural/Wiring.lean#L576) holds for arbitrary finite portal, interior, gadget, and base-graph vertex types
  (`[Fintype P]`, `[Fintype S]`, `[Fintype W]`, `[Fintype V_T]`) with `1 ≤ Fintype.card P` and
  `2 ≤ Fintype.card V_T`, generalizing `p ∈ {2, 3}` in the manuscript.
- [`prop4_missed_minDegree`](../../LinialCounterexamples/Structural/MissedSet.lean#L278), [`prop4_missed_regular`](../../LinialCounterexamples/Structural/MissedSet.lean#L329), [`prop4_missed_edgeless`](../../LinialCounterexamples/Structural/MissedSet.lean#L409), and
  [`prop4_missed_covering`](../../LinialCounterexamples/Structural/MissedSet.lean#L473) are proved for all `1 ≤ p < δ` rather than only `p ∈ {2, 3}`.
- [`prop4_missed_edgeless`](../../LinialCounterexamples/Structural/MissedSet.lean#L409) and [`prop4_missed_covering`](../../LinialCounterexamples/Structural/MissedSet.lean#L473) drop the missed-set cardinality and miss-count
  upper-bound hypotheses (`hM_card`, `hc_upper`) from Proposition 4's preamble, holding for every
  `M` satisfying the covering conditions and every internal graph `G_S : SimpleGraph (Fin (δ - p))`.
- [`lemma5_attachment`](../../LinialCounterexamples/Gadget/Attachment.lean#L420) is proved for all `1 ≤ p < δ` without requiring `δ ≥ 4`, holding for every
  `δ ≥ 2`.
- [`remark6_small_degrees`](../../LinialCounterexamples/Main.lean#L149) is proved for all `δ ≥ 3`, subsuming `δ ∈ {6, 7, 8}`.

## 2. Proof outline

The formal proof spans thirteen modules under [`LinialCounterexamples/`](../../LinialCounterexamples) following the manuscript's
decomposition:

1. **Duality and refutation criterion** ([`LinialCounterexamples.Introduction`](../../LinialCounterexamples/Introduction.lean)):
   [`LinialCounterexamples.maxLeaves_eq_sub_connectedDomNumber`](../../LinialCounterexamples/Introduction.lean#L185) converts spanning-tree leaf
   maximization into connected domination minimization (`γ_c(G)`). Non-leaves of a spanning tree
   induce a connected dominating set; conversely, any spanning tree of a minimal connected dominating
   set extends by attaching every outside vertex to an adjacent dominating vertex without creating
   new non-leaves. [`not_linialConjectureFor_of_family`](../../LinialCounterexamples/Introduction.lean#L474) then deduces `¬ LinialConjectureFor δ` from
   any infinite `L`-block family whose growth rate `b/m` exceeds `3/(δ+1)`.
2. **Global-to-local wiring reduction** ([`LinialCounterexamples.Structural.RootedDomination`](../../LinialCounterexamples/Structural/RootedDomination.lean),
   [`LinialCounterexamples.Structural.Wiring`](../../LinialCounterexamples/Structural/Wiring.lean),
   [`LinialCounterexamples.Basic.Combinatorics.SimpleGraph.Multigraph`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/Multigraph.lean)):
   Linking `L ≥ 2` copies of a [`WiringBlock`](../../LinialCounterexamples/Structural/Wiring.lean#L22) along a connected `p`-regular loopless multigraph `T`
   ([`SimpleGraph.LooplessMultigraph.cycleWiring`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/Multigraph.lean#L135) for `p = 2` on all `L ≥ 2`;
   [`SimpleGraph.LooplessMultigraph.cubicWiring`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/Multigraph.lean#L198) for `p = 3` on even `L ≥ 2`) preserves connectivity
   ([`wiredGraph_connected`](../../LinialCounterexamples/Structural/Wiring.lean#L91)) and interior degrees ([`wiredGraph_nonportal_degree`](../../LinialCounterexamples/Structural/Wiring.lean#L220)), and fixes portal
   degrees at `|P| + |S|` ([`wiredGraph_portal_degree`](../../LinialCounterexamples/Structural/Wiring.lean#L137)). [`lemma2_wiring`](../../LinialCounterexamples/Structural/Wiring.lean#L576) proves
   `γ_c(G_T) = (γ_c(B'; q) + 1) * L - 2`: any global connected dominating set projects onto a
   connected block quotient graph `H_C` with at least `L - 1` inter-block edges, forcing at least
   `2L - 2` portals alongside `γ_c(B'; q) - 1` non-portal vertices per block, while conversely
   combining the `2L - 2` portal endpoints of a spanning tree of `T` with optimal rooted dominating
   sets of each reduced block `B'` gives a global connected dominating set of that size.
3. **Almost-regular realization and missed-set blocks**
   ([`LinialCounterexamples.Basic.Combinatorics.SimpleGraph.AlmostRegular`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/AlmostRegular.lean),
   [`LinialCounterexamples.Structural.MissedSet`](../../LinialCounterexamples/Structural/MissedSet.lean)):
   [`SimpleGraph.exists_degree_eq_of_sub_le_one`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/AlmostRegular.lean#L311) constructs a simple graph realizing any degree
   sequence `d : Fin s → ℕ` with `d i ≤ s - 1`, `|d i - d j| ≤ 1`, and even sum by starting from
   an arbitrary `(∑ i, d i) / 2`-edge subgraph of `K_s` and decreasing `∑ i, (G.degree i)^2` via
   edge switches. [`missedSetBlock`](../../LinialCounterexamples/Structural/MissedSet.lean#L40) combines `K_δ = P ∪ S` modifications `M_j ⊂ S` (`G_S` on `S`,
   `Hᶜ` on `W`):
   - [`prop4_missed_minDegree`](../../LinialCounterexamples/Structural/MissedSet.lean#L278) (`G_S = K_s`) and [`prop4_missed_regular`](../../LinialCounterexamples/Structural/MissedSet.lean#L329) (realizing balanced `G_S` via
     [`SimpleGraph.exists_degree_eq_of_sub_le_one`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/AlmostRegular.lean#L311)) establish minimum degree `δ` and `δ`-regularity;
   - [`prop4_missed_edgeless`](../../LinialCounterexamples/Structural/MissedSet.lean#L409) proves `γ_c(G_T) = 4L - 2` (`γ_c(B'; q) = 3`) when `H = ⊥` and `M`
     covers `S`;
   - [`prop4_missed_covering`](../../LinialCounterexamples/Structural/MissedSet.lean#L473) proves `γ_c(G_T) = 5L - 2` (`γ_c(B'; q) = 4`) when `H` is
     disconnected and `M` satisfies conditions `(C1)` and `(C2)`.
4. **Infinite families and gadgets**:
   - **Clique family** ([`LinialCounterexamples.CliqueFamily`](../../LinialCounterexamples/CliqueFamily.lean)): for `δ ∈ {12, 16}` or `18 ≤ δ`
     (`p = 2`, `s = δ - 2`, `w ∈ {w0 δ, wReg δ}`), [`cliqueMissedSets`](../../LinialCounterexamples/CliqueFamily.lean#L167) takes cyclic intervals of size
     `w - 3` wrapped around `Fin s`. [`w0_eq_sInf`](../../LinialCounterexamples/CliqueFamily.lean#L56), [`eq3_1_strict`](../../LinialCounterexamples/CliqueFamily.lean#L64), and [`clique_params_bounds`](../../LinialCounterexamples/CliqueFamily.lean#L90) verify
     `3w < δ + 4` and `4/(δ+w) > 3/(δ+1)`, while [`cliqueMissedSets_cover`](../../LinialCounterexamples/CliqueFamily.lean#L199),
     [`cliqueMissedSets_missCount_bounds`](../../LinialCounterexamples/CliqueFamily.lean#L344), and [`cliqueFamily_parity`](../../LinialCounterexamples/CliqueFamily.lean#L369) check covering, miss-count
     balance, and parity to yield [`cliqueFamily_minDegree`](../../LinialCounterexamples/CliqueFamily.lean#L445) and [`cliqueFamily_regular`](../../LinialCounterexamples/CliqueFamily.lean#L512). For `δ = 15`,
     [`degree15MissedSets`](../../LinialCounterexamples/CliqueFamily.lean#L600) (`p = 3`, `s = 12`, `w = 6`, disjoint pairs `M_j = {2j, 2j+1}`) gives
     [`degree15_regular`](../../LinialCounterexamples/CliqueFamily.lean#L619) along [`SimpleGraph.LooplessMultigraph.cubicWiring`](../../LinialCounterexamples/Basic/Combinatorics/SimpleGraph/Multigraph.lean#L198) for even `L ≥ 2`.
   - **Covering family** ([`LinialCounterexamples.CoveringFamily`](../../LinialCounterexamples/CoveringFamily.lean)): for `p ∈ {2, 3}`, `k ≥ 4`,
     `δ = 4k - p - 4`, taking `H = matchingGraph k` (disjoint union of `k` edges on `2k` vertices)
     and `M` formed from a balanced complement-free family `σ : Fin s → Finset (Fin k)` ([`IsBalanced`](../../LinialCounterexamples/CoveringFamily.lean#L20),
     [`IsComplementFree`](../../LinialCounterexamples/CoveringFamily.lean#L25)) yields [`coveringFamily_regular`](../../LinialCounterexamples/CoveringFamily.lean#L309) with `b = 5` and `m = δ + 2k`. Explicit
     multisets [`sigma10`](../../LinialCounterexamples/CoveringFamily.lean#L322), [`sigma13`](../../LinialCounterexamples/CoveringFamily.lean#L334), [`sigma14`](../../LinialCounterexamples/CoveringFamily.lean#L345), and [`sigma17`](../../LinialCounterexamples/CoveringFamily.lean#L358) prove [`degree10_regular`](../../LinialCounterexamples/CoveringFamily.lean#L383),
     [`degree13_regular`](../../LinialCounterexamples/CoveringFamily.lean#L392), [`degree14_regular`](../../LinialCounterexamples/CoveringFamily.lean#L401), and [`degree17_regular`](../../LinialCounterexamples/CoveringFamily.lean#L410).
   - **Single-root attachment gadgets** ([`LinialCounterexamples.Gadget.Attachment`](../../LinialCounterexamples/Gadget/Attachment.lean),
     [`LinialCounterexamples.Gadget.Degree9`](../../LinialCounterexamples/Gadget/Degree9.lean), [`LinialCounterexamples.Gadget.Degree11`](../../LinialCounterexamples/Gadget/Degree11.lean)):
     [`lemma5_attachment`](../../LinialCounterexamples/Gadget/Attachment.lean#L420) computes `γ_c(G_T) = (γ_c(W; a) + 3) * L - 2` whenever `(W, a)` has
     `deg_W(a) = p` and nonroot degrees `≥ δ`. For `δ = 9`, [`gadget9`](../../LinialCounterexamples/Gadget/Degree9.lean#L47) (`14` vertices, `deg a = 3`,
     9-regular elsewhere) is verified via [`lemma6_gadgetnine`](../../LinialCounterexamples/Gadget/Degree9.lean#L138) (`γ_c(W_9; a) = 4`), yielding
     [`degree9_regular`](../../LinialCounterexamples/Gadget/Degree9.lean#L293) (`b = 7, m = 23`). For `δ = 11`, [`gadget11`](../../LinialCounterexamples/Gadget/Degree11.lean#L69) (`20` vertices indexed over
     `{{0, 1, 2, 3}, {0}, {1}, {2}, {3}, {1, 2}}` in `Fin 4`, `deg a = 2`, nonroot degrees `≥ 11`) is
     verified via [`lemma7_gadget`](../../LinialCounterexamples/Gadget/Degree11.lean#L693) (`γ_c(W_11; a) = 5`), yielding [`degree11_minDegree`](../../LinialCounterexamples/Gadget/Degree11.lean#L858) (`b = 8, m = 31`).
5. **Assembly** ([`LinialCounterexamples.Main`](../../LinialCounterexamples/Main.lean)):
   Combines all regimes into [`LinialCounterexamples.theorem1_part1`](../../LinialCounterexamples/Main.lean#L23),
   [`LinialCounterexamples.theorem1_part2`](../../LinialCounterexamples/Main.lean#L39), [`LinialCounterexamples.theorem1_part3`](../../LinialCounterexamples/Main.lean#L59),
   [`LinialCounterexamples.theorem1`](../../LinialCounterexamples/Main.lean#L72), and [`LinialCounterexamples.linial_conjecture_fails`](../../LinialCounterexamples/Main.lean#L109), alongside
   [`delta9_example`](../../LinialCounterexamples/Main.lean#L119), [`table2_bounds`](../../LinialCounterexamples/Main.lean#L131), and [`remark6_small_degrees`](../../LinialCounterexamples/Main.lean#L149).

## 3. Prior work and literature

Search conducted on `2026-12-22` across arXiv, web search, and GitHub.

### Before this work

- **Storer (1981)** (*Constructing full spanning trees for cubic graphs*, Inform. Process. Lett. 13(1),
  8–11, published) investigated the `n/4 + 2` bound for cubic graphs.
- **Griggs, Kleitman, and Shastri (1989)** (*Spanning trees with many leaves in cubic graphs*,
  J. Graph Theory 13(6), 669–695, published) proved `n/4 + 2` with sharpness for connected cubic
  graphs.
- **Linial (1987)** (private communication; reported in Kleitman and West, 1991, p. 99) proposed the
  conjecture that every connected `n`-vertex graph (`n > δ ≥ 3`) of minimum degree at least `δ`
  admits a spanning tree with at least `((δ - 2)/(δ + 1)) * n + c_δ` leaves for some constant
  `c_δ`.
- **Kleitman and West (1991)** (*Spanning trees with many leaves*, SIAM J. Discrete Math. 4(1),
  99–106, published) proved Linial's conjecture for `δ = 3` (`l(n, 3) ≥ n/4 + 2`) and `δ = 4`
  (`l(n, 4) ≥ (2n + 8)/5`), and gave necklaces of `K_{δ+1} - e` blocks showing that the leading
  slope `(δ - 2)/(δ + 1)` cannot be exceeded.
- **Griggs and Wu (1992)** (*Spanning trees in graphs of minimum degree 4 or 5*, Discrete Math.
  104(2), 167–183, published) settled `δ = 5` (`l(n, 5) ≥ n/2 + 2`) and gave an algorithmic proof
  with sharpness constructions for `δ ∈ {4, 5}`.
- **Simarova (2017/2019)** (*A bound on the number of leaves in a spanning tree of a connected graph
  of minimum degree 6*, Zap. Nauchn. Sem. POMI 464 (2017), 112–131; English transl. J. Math. Sci.
  236(5), 2019, 542–553, published) proved `l(n, 6) ≥ 11n/21`, leaving `δ = 6` unresolved against
  Linial's `4n/7` leading slope.
- **Alon (1990)** (*Transversal numbers of uniform hypergraphs*, Graphs Combin. 6(1), 1–4,
  published) proved tight asymptotic hypergraph transversal / domination lower bounds of order
  `(1 + o(1)) * (ln k / k) * n` on random `k`-uniform hypergraphs and regular graphs, showing that
  Linial's conjecture fails for all sufficiently large `δ`.
- **Caro, West, and Yuster (2000)** (*Connected domination and spanning trees with many leaves*,
  SIAM J. Discrete Math. 13(2), 202–211, published) proved the matching upper bound
  `γ_c(G) ≤ (1 + o_δ(1)) * (ln(δ + 1) / (δ + 1)) * n` alongside sequential and parallel
  algorithms, and noted failure of Linial's conjecture for large `δ` via random regular graphs.
- **Alon and Wormald (2010)** (*High degree graphs contain large-star factors*, *Fête of
  Combinatorics and Computer Science*, Bolyai Soc. Math. Stud. **20**, Springer, pp. 9–21,
  published) proved that every finite simple
  graph of minimum degree `d` contains a spanning star forest whose components have size
  `Ω((d / log d)^{1/3})`.
- **Jahanbekam (2026)** (*Spanning Trees with Many Leaves in Graphs of Minimum Degree at Least 7*,
  [arXiv:2609.30354](https://arxiv.org/abs/2609.30354), preprint submitted `2026-09-24`) gave a
  polynomial-time algorithm yielding `l(n, 7) ≥ (25200/46189) * n > 0.5455n` and recursive lower
  bounds for all `δ ≥ 7` (including `0.5850n` at `δ = 8`, `0.6151n` at `δ = 9`, `0.6413n` at
  `δ = 10`, tabulated for `7 ≤ δ ≤ 25`), whose values appear for reference in Table 2 of the
  manuscript.

### Concurrent work and open questions

- No earlier or concurrent published paper or preprint giving explicit deterministic counterexamples
  to Linial's conjecture down to `δ ≥ 9` was found in the `2026-12-22` literature search.
- Combined with the proved affirmative cases `δ ∈ {3, 4, 5}`, the smallest failure degree `δ*`
  satisfies `6 ≤ δ* ≤ 9`. Whether Linial's conjecture holds or fails at `δ ∈ {6, 7, 8}`, and
  whether `11`-regular counterexamples exist, remains open (for `δ ∈ {6, 7, 8}`,
  [`remark6_small_degrees`](../../LinialCounterexamples/Main.lean#L149) reduces finding counterexamples via `p = 2` attachment to constructing a
  single rooted gadget `(W, a)` with `γ_c(W; a) > (3w - 3) / (δ + 1)`).

### Related formalizations

- [`luong-anh/many-leaves`](https://github.com/luong-anh/many-leaves) (GitHub, public repository,
  Lean `v4.36.0`, updated `2026-12-18`) formalizes Jahanbekam's lower-bound theorem and algorithm
  from `arXiv:2609.30354v1`. No prior formalization of deterministic counterexamples to Linial's
  conjecture was found in the `2026-12-22` search across GitHub and the Lean literature.

## 4. Verification

- [`scripts/Audit.lean`](../../scripts/Audit.lean) verifies that every declaration in the library modules and
  [`LinialCounterexamples.Solution`](../../palomar/LinialCounterexamples/Solution.lean) depends only on Lean's standard axioms
  ([`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice), [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound)).
- [`palomar/LinialCounterexamples/Challenge.lean`](../../palomar/LinialCounterexamples/Challenge.lean) and [`palomar/LinialCounterexamples/Solution.lean`](../../palomar/LinialCounterexamples/Solution.lean)
  package the formal statement of record and verified proofs for Palomar's Comparator check against
  [`palomar/LinialCounterexamples/comparator.json`](../../palomar/LinialCounterexamples/comparator.json).
