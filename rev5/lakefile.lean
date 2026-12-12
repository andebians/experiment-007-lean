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
  (569 files), byte-identical copies placed in `oai/` by `tools/fetch_oai.sh`, which checks them
  against `tools/oai_manifest.sha256`.  They are not committed to this repository.
* `Decode5OAI`: discharges `AbcMax j K` (and with it the multiplicative `AbcPow j K` of
  revision 4) with the theorem `log_radical_bound` of that closure, and states the
  unconditional consequences.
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
