import Lake
open Lake DSL

/-! Experiment 007, revision 5: the maximum form of the effective abc inequality.

This package lives in the subdirectory `rev5/` of the repository and has its own toolchain
(`lean-toolchain`, Lean 4.34.1) and Mathlib pin (`lake-manifest.json`, the commit used by the
OpenAI repository `openai/math` at commit 0a7d702ba75db81ba09de7600adeefcd637588c1).  The package
of revisions 2 to 4 at the root of the repository is not changed and keeps its own toolchain
(Lean 4.33.1); its default build is what a replay of the repository compiles.

Libraries:

* `Decode`: the proof files of revision 4, compiled here *from the same files* (`srcDir := ".."`,
  i.e. the directory `Decode/` at the root of the repository), unchanged, with this toolchain.
* `Decode5`: the new results, proved from a generic maximum-form abc statement `AbcMax j K`.
  Imports Mathlib and `Decode` only.
* `OAI`: the transitive import closure of `OAI.NumberTheory.ABC.Effective.Main` of `openai/math`
  (569 files), bundled in `oai/` for a clean build and checked against `tools/oai_manifest.sha256`
  by `../verify_rev5.py`. The extended audit fetches its own inputs.
* `Decode5OAI`: discharges `AbcMax j K` (and with it the multiplicative `AbcPow j K` of
  revision 4) with the theorem `log_radical_bound` of that closure, and states the
  unconditional consequences.

With `OAI_FOUR=1`, `tools/fetch_oai.sh` also places in `oai/` the 385 further files of the closure
of `OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException` (850 files in all), checked against
`tools/oai_four_manifest.sha256`; the library `OAI` (all files `OAI.*` in `oai/`) then contains
them too.  `AuditFour.lean` (not a library) prints the axioms of the two theorems of that module,
and `ComparatorChallengesFour` is the corresponding challenge file.  `verify.sh` uses them in
step 10, only with `OAI_FOUR=1`.
-/

package decode007rev5 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- The six proof files of revision 4 (the root directory `Decode/`), unchanged. -/
lean_lib Decode where
  srcDir := ".."
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]
  roots := #[`Decode.Hypotheses, `Decode.Height, `Decode.Sharp, `Decode.SharpReal,
    `Decode.Decoding, `Decode.Tail]

/-- New results relative to a generic maximum-form abc statement. -/
@[default_target]
lean_lib Decode5 where
  roots := #[`Decode5]
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

/-- The vendored effective-abc closure of `openai/math` (fetched by `tools/fetch_oai.sh`). -/
lean_lib OAI where
  srcDir := "oai"
  roots := #[`OAI.NumberTheory.ABC.Effective.Main]
  globs := #[`OAI.+]

/-- The bridge to the formalised effective abc theorem and the unconditional consequences. -/
@[default_target]
lean_lib Decode5OAI where
  roots := #[`Decode5OAI]
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

/-- OpenAI's challenge file for the effective abc theorem (statements with `sorry`), used only by
`tools/compare_challenge.py` to compare the printed statements with those of the solution module.
Not imported by any library of this package. -/
lean_lib ComparatorChallenges where
  srcDir := "oai"
  roots := #[`ComparatorChallenges.EffectiveABC]

/-- OpenAI's challenge file for the four-term theorem (statement with `sorry`), fetched only with
`OAI_FOUR=1` and used only by `tools/compare_challenge.py --four`.  Not imported by any library of
this package. -/
lean_lib ComparatorChallengesFour where
  srcDir := "oai"
  roots := #[`ComparatorChallenges.MinimalFourTermException]

/-- Print statements, axioms and decoder examples in the default replay log. -/
@[default_target]
lean_lib Audit5 where
  roots := #[`Audit5]

/-- Improved sufficient cutoffs from the same effective abc theorem. -/
@[default_target]
lean_lib Cutoffs where
  roots := #[`Cutoffs]
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]
