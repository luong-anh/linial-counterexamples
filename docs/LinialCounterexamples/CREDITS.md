# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Research director and maintainer: Anh Luong (directed both the December 2026 manuscript
  preparation and the `2026-12-22` Lean formalization, and chose the formalization scope:
  `original-results` mode, `Apache-2.0` license, Lean and Mathlib `v4.37.0`, Palomar target
  restricted to the counterexample constructions; did not personally write the mathematical or
  Lean proofs).
- Mathematical discovery and manuscript draft (December 2026, prior to the formalization): The
  mathematical constructions, informal proofs, and manuscript drafts in
  [`paper/manuscript.tex`](../../paper/manuscript.tex) (compiled PDF:
  [`paper/manuscript.pdf`](../../paper/manuscript.pdf), dated
  `December 22, 2026`) were generated primarily by AI under the direction of Anh Luong prior to
  the logged formalization sessions. The manuscript was an unpublished internal draft and had never
  been posted or published elsewhere; this repository and Palomar submission are the first public
  presentation of the results.
- Lean formalization (`2026-12-22`): Lean definitions, statements, proofs, verification scripts,
  and formalization documentation were generated from that internal draft by Antigravity in
  T3 Code across two session segments on `2026-12-22`, using:
  - `Gemini Helium` (high reasoning effort) as the coordinating main session in Phases 0–2;
  - `Gemini Hydrogen` (xhigh reasoning effort) as the coordinating main session in Phases 3–6 and 8,
    and for all 10 sub-agents (`Statement Reviewer`, 8 Phase 4 proof sub-agents, and
    `Documentation Reviewer`);
  - `Gemini Hydrogen` (medium reasoning effort) as the coordinating main session in Phase 7.
- Procedure: [`formalize-math-paper`](https://github.com/vltanh/formalize-math-paper) (`v4.8.2`,
  commit `3350ed3c32b367575f56f71c2b011ef75bbbe489`).
- Review: AI-agent reviewed (`Statement Reviewer`, `Gemini Hydrogen` xhigh reasoning effort, Phase 3;
  `Documentation Reviewer`, `Gemini Hydrogen` xhigh reasoning effort, Phase 8). No human has yet
  reviewed the Lean proofs line by line.

## Initial formalization (2026-12-22)

How it was made:

- Phases 0–2 (`10:22:37–10:36:23 PST`): `Gemini Helium` (high) inventoried the unpublished
  internal manuscript TeX and PDF (added to the repository as
  [`paper/manuscript.tex`](../../paper/manuscript.tex) and
  [`paper/manuscript.pdf`](../../paper/manuscript.pdf)), checked explicit
  numerical constructions in Python, set up the Lean `v4.37.0` / Mathlib `v4.37.0` module
  layout, and verified the baseline `lake build`.
- Phase 3 (`11:24:39–11:55:01 PST`): `Gemini Hydrogen` (xhigh) wrote the shared definitions in
  [`LinialCounterexamples/Defs.lean`](../../LinialCounterexamples/Defs.lean), all `94` library theorem statements across `12` proof modules,
  [`scripts/sync_challenge_defs.py`](../../scripts/sync_challenge_defs.py), and [`palomar/LinialCounterexamples/Challenge.lean`](../../palomar/LinialCounterexamples/Challenge.lean) (`204` lines,
  `14` `sorry`s); `Statement Reviewer` (`research`, `Gemini Hydrogen` xhigh) checked all statements
  against the TeX source and caught one dropped section-variable issue before baseline `6a7d104`.
- Phase 4 (`11:55:37–12:24:39` and `15:15:01–15:59:46 PST`): `Gemini Hydrogen` (xhigh) completed
  all `94` library proofs across three dependency waves using 8 `self` sub-agents (`Basic and Rooted Prover`,
  `Introduction Prover`, `Structural Prover`, two `Gadget Prover` agents, `MissedSet Prover`,
  `Family Prover`, and `Main Prover`) plus main-session completion of [`LinialCounterexamples.Structural.Wiring`](../../LinialCounterexamples/Structural/Wiring.lean).
- Phases 6–7 (`16:10:57–16:57:12 PST`): `Gemini Hydrogen` (xhigh) added
  [`palomar/LinialCounterexamples/Solution.lean`](../../palomar/LinialCounterexamples/Solution.lean), [`palomar/LinialCounterexamples/comparator.json`](../../palomar/LinialCounterexamples/comparator.json),
  and [`scripts/Audit.lean`](../../scripts/Audit.lean) (`1,286` declarations checked; Comparator passed with `nanoda` and under
  6-kernel `--paranoid` mode); `Gemini Hydrogen` (medium) removed unused tactic branches in
  [`LinialCounterexamples.Structural.MissedSet`](../../LinialCounterexamples/Structural/MissedSet.lean).
- Phase 8 (`16:59:03–17:11:31 PST` to [`OVERVIEW.md`](OVERVIEW.md)): `Gemini Hydrogen` (xhigh) checked the
  literature, wrote [`OVERVIEW.md`](OVERVIEW.md), added [`scripts/linkify_docs.py`](../../scripts/linkify_docs.py) and [`scripts/check_md_tables.py`](../../scripts/check_md_tables.py),
  and engaged `Documentation Reviewer` (`research`, `Gemini Hydrogen` xhigh) to verify [`OVERVIEW.md`](OVERVIEW.md)
  against the TeX source and Lean declarations before commit `2b322a9`.

Figures, from `2026-12-22 10:22:37 PST` (`2026-12-22T18:22:37Z`) to `2026-12-22 17:11:31 PST`
(`2026-12-23T01:11:31Z`, commit `2b322a9` completing [`OVERVIEW.md`](OVERVIEW.md)):

- Elapsed time: `6.82 h` wall-clock (`6 h 48 min 54 s`) overall; `2.81 h` (`168.4 min`) across
  active logged session windows (excluding pauses between user requests at
  `10:36:23–11:13:40`, `11:13:40–11:24:39`, `12:24:39–15:15:01`, `15:59:46–16:10:57`,
  `16:33:54–16:42:09`, and `16:57:12–16:59:03 PST`).
- Sub-agents: `10` launched (`1` `Statement Reviewer`, `8` proof sub-agents, `1`
  `Documentation Reviewer`), at most `2` running concurrently, total sub-agent working time
  `1.75 h` (`105.0 min`, `6,300.0 s`; `1` follow-up resumption for `Documentation Reviewer`, `0`
  resumptions among the other `9` sub-agents).
- Tool calls and tokens (recorded sub-agents): `487` tool calls; `0.77M` output (`765,092`),
  `2.37M` input (`2,372,818`), and `46.62M` cache reads (`46,622,106`).
- Model calls: `342` recorded sub-agent calls (`Gemini Hydrogen`, xhigh). Main-session API call,
  tool call, and token totals are omitted because they are not aggregated across session
  compactions by the platform; main-session timestamps and model switches come from the run log.
