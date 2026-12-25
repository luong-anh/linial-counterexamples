# Explicit Counterexamples to Linial's Conjecture for All δ ≥ 9

[![Lean CI](https://github.com/luong-anh/linial-counterexamples/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/luong-anh/linial-counterexamples/actions/workflows/lean_action_ci.yml)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000107.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000107)

The [Hexagon preprint (2612.07341v1)](https://hexagonmath.org/2612.07341v1) was posted on
December 24, 2026.

Linial (1987) conjectured that every connected $n$-vertex simple graph ($n > \delta \ge 3$) of
minimum degree at least $\delta$ contains a spanning tree with at least
$\frac{\delta - 2}{\delta + 1}n + c_\delta$ leaves for a constant $c_\delta$ depending only on
$\delta$. While known to hold for $\delta \in \{3, 4, 5\}$ and known to fail asymptotically for
sufficiently large $\delta$ via random regular graphs, to our knowledge no comparably small explicit
failure degree had been established in the literature surveyed on `2026-12-22`. This repository
formalizes deterministic block-wiring, missed-set, covering, and single-root attachment
constructions refuting Linial's conjecture for every integer $\delta \ge 9$ ($\delta$-regular
for every $\delta \ge 9$ except $\delta = 11$) from the December 22, 2026 manuscript draft
[`paper/manuscript.tex`](paper/manuscript.tex)
([PDF](paper/manuscript.pdf)), which was unpublished at the time of formalization.
Research direction, maintenance, and scope were led by Anh Luong, who did not personally write the
mathematical or Lean proofs: the mathematical constructions, informal proofs, and manuscript drafts
were generated primarily by AI under Anh Luong's direction in December 2026 prior to
formalization, and the Lean 4 statements, Lean proofs, verification scripts, and formalization
documentation were generated on `2026-12-22` by Antigravity (`Gemini Helium` and `Gemini Hydrogen`
in T3 Code).

All constructions, structural lemmas, and the `14` Palomar statements of record in
[`palomar/LinialCounterexamples/Challenge.lean`](palomar/LinialCounterexamples/Challenge.lean) are verified completely in Lean 4 and Mathlib
`v4.37.0` with no `sorry`s outside the Challenge, no custom axioms, and no conditional hypotheses.
In Section 6, [`table2_bounds`](LinialCounterexamples/Main.lean#L131) checks the exact upper-bound vs. Linial-target inequalities for
`9 ≤ δ ≤ 18`; Jahanbekam's numerical lower-bound column in Table 2 is outside project scope.

## Status

| Section | Coverage | Status |
| --- | --- | --- |
| §1 Introduction & Theorem 1 | [`LinialCounterexamples.Introduction`](LinialCounterexamples/Introduction.lean), [`LinialCounterexamples.Main`](LinialCounterexamples/Main.lean) | Proved ([`LinialCounterexamplesChallenge.linial_conjecture_fails`](palomar/LinialCounterexamples/Challenge.lean#L201), [`LinialCounterexamplesChallenge.theorem1`](palomar/LinialCounterexamples/Challenge.lean#L155), [`delta9_example`](LinialCounterexamples/Main.lean#L119), duality) |
| §2 Structural lemmas | [`LinialCounterexamples.Structural.RootedDomination`](LinialCounterexamples/Structural/RootedDomination.lean), [`LinialCounterexamples.Structural.Wiring`](LinialCounterexamples/Structural/Wiring.lean), [`LinialCounterexamples.Basic.Combinatorics.SimpleGraph.AlmostRegular`](LinialCounterexamples/Basic/Combinatorics/SimpleGraph/AlmostRegular.lean), [`LinialCounterexamples.Basic.Combinatorics.SimpleGraph.Multigraph`](LinialCounterexamples/Basic/Combinatorics/SimpleGraph/Multigraph.lean), [`LinialCounterexamples.Structural.MissedSet`](LinialCounterexamples/Structural/MissedSet.lean) | Proved ([`lemma2_wiring`](LinialCounterexamples/Structural/Wiring.lean#L576) for `p ≥ 1`, [`SimpleGraph.exists_degree_eq_of_sub_le_one`](LinialCounterexamples/Basic/Combinatorics/SimpleGraph/AlmostRegular.lean#L311), `prop4_missed_*` for `1 ≤ p < δ`) |
| §3 Clique-block family | [`LinialCounterexamples.CliqueFamily`](LinialCounterexamples/CliqueFamily.lean) | Proved (`δ ∈ {12, 16}` or `18 ≤ δ`, plus `δ = 15`) |
| §4 Covering family | [`LinialCounterexamples.CoveringFamily`](LinialCounterexamples/CoveringFamily.lean) | Proved (`δ ∈ {10, 13, 14, 17}`) |
| §5 Attachment gadgets | [`LinialCounterexamples.Gadget.Attachment`](LinialCounterexamples/Gadget/Attachment.lean), [`LinialCounterexamples.Gadget.Degree9`](LinialCounterexamples/Gadget/Degree9.lean), [`LinialCounterexamples.Gadget.Degree11`](LinialCounterexamples/Gadget/Degree11.lean) | Proved ([`lemma5_attachment`](LinialCounterexamples/Gadget/Attachment.lean#L420) for `1 ≤ p < δ`, `δ ≥ 2`; `δ = 9, 11` gadgets) |
| §6 Concluding remarks | [`LinialCounterexamples.Main`](LinialCounterexamples/Main.lean) | Proved for [`table2_bounds`](LinialCounterexamples/Main.lean#L131) (`9 ≤ δ ≤ 18` upper bounds) and [`remark6_small_degrees`](LinialCounterexamples/Main.lean#L149) (Remark 8, `δ ≥ 3`); Jahanbekam Table 2 column outside scope |

## Main results

| Result | Lean declaration | Role | Summary |
| --- | --- | --- | --- |
| Refutation (`δ ≥ 9`) | [`LinialCounterexamplesChallenge.linial_conjecture_fails`](palomar/LinialCounterexamples/Challenge.lean#L201) | Challenge | `¬ LinialConjectureFor δ` for all `9 ≤ δ` |
| Theorem 1 | [`LinialCounterexamplesChallenge.theorem1`](palomar/LinialCounterexamples/Challenge.lean#L155) | Challenge | Attainable `(b, m)` with `b/m > 3/(δ+1)` and `δ`-regular graphs (`δ ≠ 11`) for all `9 ≤ δ` |
| Theorem 1(i) | [`LinialCounterexamplesChallenge.theorem1_part1`](palomar/LinialCounterexamples/Challenge.lean#L166) | Challenge | Clique parameters `(4, δ + w0 δ)` and regular `(4, δ + wReg δ)` for `δ ∈ {12, 16}` or `18 ≤ δ` |
| Theorem 1(ii) | [`LinialCounterexamplesChallenge.theorem1_part2`](palomar/LinialCounterexamples/Challenge.lean#L177) | Challenge | Regular parameters `(5, 18), (5, 23), (5, 24), (4, 21), (5, 29)` for `δ ∈ {10, 13, 14, 15, 17}` |
| Theorem 1(iii) | [`LinialCounterexamplesChallenge.theorem1_part3`](palomar/LinialCounterexamples/Challenge.lean#L193) | Challenge | Regular `(7, 23)` at `δ = 9` (even `L`) and min-degree `(8, 31)` at `δ = 11` |
| Leaf–domination duality | [`LinialCounterexamplesChallenge.maxLeaves_eq_sub_connectedDomNumber`](palomar/LinialCounterexamples/Challenge.lean#L136) | Challenge | `maxLeaves G = Fintype.card V - connectedDomNumber G` for connected `G` (`\|V\| ≥ 3`) |
| Conjecture equivalence | [`LinialCounterexamplesChallenge.linialConjectureFor_iff_connectedDomNumber`](palomar/LinialCounterexamples/Challenge.lean#L142) | Challenge | Equivalence between `LinialConjectureFor δ` and `γ_c(G) ≤ 3/(δ+1) * n - c` (`3 ≤ δ`) |
| Baseline checks | [`LinialCounterexamplesChallenge.connectedDomNumber_completeGraph`](palomar/LinialCounterexamples/Challenge.lean#L111), [`LinialCounterexamplesChallenge.w0_twelve`](palomar/LinialCounterexamples/Challenge.lean#L130), etc. | Challenge | `7` concrete compared theorems (`K_n`, `C_n`, `l(4,3)=3`, `w_0(12)=5`, `w_reg(19)=7`); `9` compared theorems total with the two bridges above |
| Concrete `δ = 9` example | [`delta9_example`](LinialCounterexamples/Main.lean#L119) | Library | 9-regular graphs at `n = 23L` (even `L ≥ 2`) with `maxLeaves G = 16L + 2` and `16/23 < 7/10` |
| Table 2 inequalities | [`table2_bounds`](LinialCounterexamples/Main.lean#L131) | Library | Exact inequalities `1 - b/m < (δ - 2)/(δ + 1)` across `9 ≤ δ ≤ 18` |
| Small-degree Remark 8 | [`remark6_small_degrees`](LinialCounterexamples/Main.lean#L149) | Library | Attachment criterion `γ_c(W; a) > (3\|V_W\| - 3)/(δ + 1)` refuting `LinialConjectureFor δ` (`δ ≥ 3`) |

The Challenge formulates [`maxLeaves`](palomar/LinialCounterexamples/Challenge.lean#L57) via `sSup` over spanning trees `T ≤ G`, [`connectedDomNumber`](palomar/LinialCounterexamples/Challenge.lean#L67) via
`sInf` over induced-connected dominating sets, and `linialMaxLeaf n δ` over connected
`SimpleGraph (Fin n)` with `δ ≤ G.minDegree`; the nine compared theorems calibrate these against
standard values and the connected-domination formulation ([`OVERVIEW.md`](docs/LinialCounterexamples/OVERVIEW.md) Section 1).

## Generalizations proved beyond the manuscript text

Full definitions, proof structure, and all formal generalizations appear in [`OVERVIEW.md`](docs/LinialCounterexamples/OVERVIEW.md) Sections 1–2:

- [`lemma2_wiring`](LinialCounterexamples/Structural/Wiring.lean#L576) holds for arbitrary finite vertex types and every portal count `1 ≤ p` rather
  than only `p ∈ {2, 3}`;
- [`prop4_missed_minDegree`](LinialCounterexamples/Structural/MissedSet.lean#L278), [`prop4_missed_regular`](LinialCounterexamples/Structural/MissedSet.lean#L329), [`prop4_missed_edgeless`](LinialCounterexamples/Structural/MissedSet.lean#L409), and
  [`prop4_missed_covering`](LinialCounterexamples/Structural/MissedSet.lean#L473) hold for all `1 ≤ p < δ` ([`prop4_missed_edgeless`](LinialCounterexamples/Structural/MissedSet.lean#L409) and
  [`prop4_missed_covering`](LinialCounterexamples/Structural/MissedSet.lean#L473) also drop `hM_card` and `hc_upper`);
- [`lemma5_attachment`](LinialCounterexamples/Gadget/Attachment.lean#L420) holds for all `1 ≤ p < δ` and `δ ≥ 2` without requiring `δ ≥ 4`;
- [`remark6_small_degrees`](LinialCounterexamples/Main.lean#L149) holds for every `δ ≥ 3`, subsuming `{6, 7, 8}`.

## Trust and verification

- `lake build` compiles cleanly with zero errors and only the `14` intended `sorry`s in [`Challenge.lean`](palomar/LinialCounterexamples/Challenge.lean)
  (zero `admit`, `axiom`, `native_decide`, or `implemented_by`).
- `lake env lean scripts/Audit.lean` confirms every declaration in the `13` library modules and
  [`LinialCounterexamples.Solution`](palomar/LinialCounterexamples/Solution.lean) depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice), and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`palomar/LinialCounterexamples/Solution.lean`](palomar/LinialCounterexamples/Solution.lean) passes Palomar's Comparator check against
  [`palomar/LinialCounterexamples/comparator.json`](palomar/LinialCounterexamples/comparator.json) (`Lean default` and `nanoda`), and passed a
  local 6-kernel `--paranoid` run under Lean `v4.37.0` without bubblewrap.
- `scripts/sync_challenge_defs.py --check`, `scripts/linkify_docs.py --check`, and
  [`scripts/check_md_tables.py`](scripts/check_md_tables.py) pass across all files.
- Statements (`Statement Reviewer`) and [`OVERVIEW.md`](docs/LinialCounterexamples/OVERVIEW.md) (`Documentation Reviewer`) were reviewed
  against the manuscript TeX and Lean sources by independent AI sub-agents on `2026-12-22`; no
  human has yet performed a line-by-line review of the Lean proofs.

## Dependencies, Palomar, building, and layout

- **Dependencies**: Lean `v4.37.0` ([`lean-toolchain`](lean-toolchain)) and Mathlib `v4.37.0` ([`lake-manifest.json`](lake-manifest.json)),
  with no external Lean libraries beyond Mathlib.
- **Building**:

  ```sh
  lake exe cache get && lake build
  lake env lean scripts/Audit.lean
  ```

- **Palomar**: [`palomar/LinialCounterexamples/Challenge.lean`](palomar/LinialCounterexamples/Challenge.lean),
  [`palomar/LinialCounterexamples/Solution.lean`](palomar/LinialCounterexamples/Solution.lean), and
  [`palomar/LinialCounterexamples/comparator.json`](palomar/LinialCounterexamples/comparator.json). On Linux with `bubblewrap`:

  ```sh
  lake env lake comparator --config=palomar/LinialCounterexamples/comparator.json
  ```

| Directory | Contents |
| --- | --- |
| [`LinialCounterexamples/`](LinialCounterexamples) | Shared definitions (`Defs.lean`), `Introduction.lean`, graph/multigraph helpers (`Basic/`), structural reductions (`Structural/`), gadgets (`Gadget/`), families (`CliqueFamily.lean`, `CoveringFamily.lean`), and `Main.lean` |
| [`palomar/LinialCounterexamples/`](palomar/LinialCounterexamples) | Statement of record ([`Challenge.lean`](palomar/LinialCounterexamples/Challenge.lean)), verified proofs ([`Solution.lean`](palomar/LinialCounterexamples/Solution.lean)), and Comparator configuration ([`comparator.json`](palomar/LinialCounterexamples/comparator.json)) |
| [`docs/LinialCounterexamples/`](docs/LinialCounterexamples) | Formalization overview and literature review ([`OVERVIEW.md`](docs/LinialCounterexamples/OVERVIEW.md)), and provenance metrics ([`CREDITS.md`](docs/LinialCounterexamples/CREDITS.md)) |
| [`paper/`](paper) | December 22, 2026 manuscript draft used for the Lean formalization ([`manuscript.tex`](paper/manuscript.tex) and [`manuscript.pdf`](paper/manuscript.pdf)) |
| [`scripts/`](scripts) | Axiom audit (`Audit.lean`), Challenge def sync (`sync_challenge_defs.py`), doc linker (`linkify_docs.py`), and Markdown table checker (`check_md_tables.py`) |

## Related work, credits, and license

- **Prior work**: Extends known positive results (`δ = 3, 4` by Kleitman–West 1991; `δ = 5` by
  Griggs–Wu 1992; `l(n, 6) ≥ 11n/21` by Simarova 2017/2019; algorithmic bounds for `δ ≥ 7` by
  Jahanbekam `arXiv:2609.30354`, formalized in [`luong-anh/many-leaves`](https://github.com/luong-anh/many-leaves))
  and complements asymptotic random-regular disproofs (Alon 1990; Caro–West–Yuster 2000; see also
  Alon–Wormald 2010 Vol. 20) with deterministic counterexamples for all `δ ≥ 9` ([`OVERVIEW.md`](docs/LinialCounterexamples/OVERVIEW.md)
  Section 3).
- **Credits**: Research direction, maintenance, and scope by Anh Luong (who did not personally
  write the mathematical or Lean proofs). Mathematical constructions, informal proofs, and the
  manuscript draft ([`manuscript.tex`](paper/manuscript.tex),
  [`manuscript.pdf`](paper/manuscript.pdf), dated `December 22, 2026`)
  were generated primarily by AI under Anh Luong's direction in December 2026 prior to
  formalization; Lean 4 statements, Lean proofs, verification scripts, and formalization
  documentation were generated on `2026-12-22` by Antigravity (`Gemini Helium` and `Gemini Hydrogen`
  via T3 Code) following [`formalize-math-paper`](https://github.com/vltanh/formalize-math-paper).
  See [`CREDITS.md`](docs/LinialCounterexamples/CREDITS.md) for full provenance, session
  timestamps, sub-agent summaries, and token/tool metrics.
- **License**: `Apache-2.0` ([`LICENSE`](LICENSE)).
