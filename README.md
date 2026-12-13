# Experiment 007 · certXiv v3 replay candidate

[Height Bounds for Preimages of (x, y) ↦ xⁿ + 3yⁿ from a Formal Effective abc Theorem](https://github.com/andebians/math-experiments/tree/7f092ee678250cd622b11b7221589cb102d3e9e50250fe1e9c2510788819e7f3/experiments/007) · manuscript revision 5 · [certXiv record](https://certxiv.org/abs/certxiv:2612.00058)

This branch pins the inputs for a default Lake build in [rev5](rev5/). The configuration selects that project explicitly. Its default targets Decode5 and Decode5OAI compile the earlier Decode proof files as dependencies and connect the new height bounds to the formal effective abc theorem. The separate root project remains available for the older versions. See [revision 5](rev5/README.md) for precise statements, limits, and instructions for the larger independent audit.

From the repository root, check the included inputs and build with Lean 4.34.1 and the pinned Mathlib dependencies.

```sh
(cd rev5/oai && shasum -a 256 -c REPLAY.sha256)
(cd rev5 && lake build)
python3 -B verify_generated.py
python3 -B verify_numerics.py
python3 -B rev5/code/check_maxform.py
```

The [569 Lean sources](rev5/oai/OAI/) and [Apache 2.0 licence](rev5/oai/LICENSE) are byte-for-byte copies from [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), checked against [the original manifest](rev5/tools/oai_manifest.sha256). The two comparator challenge inputs are only for comparing statements in the separate audit. They are outside the proof dependencies. The main branch fetches these sources on demand. Here the default build has the complete effective abc proof inputs from the start.

The four-term argument for eventual injectivity is a written deduction. Its additional upstream sources are fetched only by the extended audit. The default build does not certify that argument or establish the announced explicit injectivity threshold. The archived build and kernel logs describe earlier runs. A new certXiv verification result requires a successful replay of this commit.

## Earlier project documentation

### Experiment 007 — conditional height bounds and decoding, in Lean 4 (revision 4)

This repository holds the formal proofs and the numerical tests of experiment 007 of
[andebians/math-experiments](https://github.com/andebians/math-experiments/tree/main/experiments/007),
"A conditional height bound for preimages of (x, y) ↦ x^n + 3y^n" (certXiv record
certxiv:2612.00058).  Revision 4 of the note (10 December 2026) refers to it.

**Revision 5 (12 December 2026)** adds the subdirectory [`rev5/`](rev5/README.md), a separate Lake
package with its own toolchain (Lean 4.34.1).  It derives bounds without hypothesis (A) from the
formal effective abc theorem `log_radical_bound` that OpenAI released on 12 December 2026 in
[openai/math](https://github.com/openai/math), and checks them with its own `rev5/verify.sh`;
with `OAI_FOUR=1` the script also compiles and checks two Lean theorems of that repository on
four-term equations, which the note uses in a hand-checked argument on hypothesis (I).
Everything below describes the root package of revisions 2 to 4, which revision 5 does not
change.

The results are conditional.  They assume two statements that were announced without proof in
December 2026 and whose Lean versions are in the public mirror
[riccardobrasca/statements_12_07](https://github.com/riccardobrasca/statements_12_07) at commit
`cf33598912f22fb27710f3dc09dba2623aa1c0af`:

* (A) `AbcInequalityRationals.Statement` (file `Statements/AbcInequalityRationals.lean`): for every
  `n`, every coprime `a, b ≥ 1` with `a + b = c` satisfy
  `c ≤ T_3(12n + 90) · rad(abc)^(1 + 1/(n+1))`, where `T_3(x) = 2^2^2^x`;
* (I) `FueterPolyaExplicit.Statement` (file `Statements/FueterPolyaExplicit.lean`): for every odd
  `n ≥ T_6(421)`, the map `(x, y) ↦ x^n + 3y^n` is injective on `ℚ × ℚ`.

Both enter only as explicit hypotheses of the theorems.  Nothing is assumed as an axiom.

## What is proved

**Library `Decode`** (the default target: `lake build`).  67 theorems in five files:
`Decode/Height.lean` (the bound of revision 1, `27 · T_3(90) · H^6`), `Decode/Sharp.lean` (the
sharpened bound at every level `j`, and the corollaries `M^(n-6) ≤ 9 · T_3(90) · H(z)^2` for
`n ≥ 6` and `M^(4n-15) ≤ 243 · T_3(126)^4 · H(z)^5` for `n ≥ 4`), `Decode/SharpReal.lean` (the
same with real exponents), `Decode/Decoding.lean` (every preimage lies in an explicit finite box;
under (I) also uniqueness) and `Decode/Tail.lean` (the image for large `n`).  Here `M` is the
largest absolute value in a primitive representation `(a/q, b/q)` of a preimage and `H(z)` the
height of the value.  The 31 main statements are printed by the `#check` lines at the end of
`Decode/Audit.lean`.

The hypotheses are `Decode007.HypA` and `Decode007.HypI`, defined in `Decode/Hypotheses.lean`.  That
file restates the definitions of the two announced files (`naturalRadical`, `NaturalInequalityAt`,
`tower`, `AbcInequality`, `InjectiveFrom`) with the same bodies, in the namespace `Decode007.Hyp`.
The library `Decode` therefore imports Mathlib and nothing else.

**Library `DecodeUpstream`** (not a default target: `lake build DecodeUpstream`).  It imports the two
announced files from the pinned mirror and proves in `DecodeUpstream/Bridge.lean`:

* `Decode007.Hyp.naturalRadical = AbcInequalityRationals.AbcStatement.naturalRadical` and
  `Decode007.Hyp.tower = AbcInequalityRationals.AbcStatement.tower`;
* `Decode007.HypA = AbcInequalityRationals.Statement` and
  `Decode007.HypI = FueterPolyaExplicit.Statement` (equalities of propositions);
* every one of the 67 theorems once more, as `Decode007.Upstream.NAME`, with the announced
  statements as hypotheses and the announced `tower` and `naturalRadical`.  The definitions
  `Abc2`, `AbcPow`, `searchBound` and `searchBound4` of `Decode` that occur in some of these
  statements are written with the restated `tower` and `naturalRadical`; Part 1 of `Bridge.lean`
  proves their announced forms (`abc2_iff`, `abcPow_iff`, `searchBound_eq`, `searchBound4_eq`).
  As printed by Lean, the statements are those of revision 3 (step 8 below).  Each is proved
  from the theorem of `Decode`.

**Why two libraries.**  Each announced file ends with `theorem statement : Statement := sorry`.
Up to revision 3 the proof files imported the announced files, so every build compiled them and
Lean reported the two placeholders as declarations that use `sorry`, although no theorem of the
package depends on them (the axiom report showed this).  The certXiv replay counts such a report
as a failure: the replay of commit `37ec772633a6139cc1a13357dd0aa7dbc9a281b6` on 9 December 2026
(job `job-6ca3c12003a6`) ended with "[lake build] exit 0, but Lean reports a declaration that uses
sorry".  Since revision 4 the default target does not compile the announced files; only
`DecodeUpstream` does.

## How it is checked

`./verify.sh` (exit status 0 and last line `== done: all checks passed ==` mean success):

1. scan of all Lean sources of this repository for `sorry`, `axiom`, `native_decide`, `opaque`,
   `extern`, several commands that define or run metaprograms (`elab`, `macro`, `syntax`,
   `run_cmd`, `initialize`, ...) and other constructs that could weaken a proof (comments and
   strings are skipped; the list of 20 words is in `tools/scan_forbidden.py`).  The list does not
   contain every command that runs a metaprogram (`run_meta`, `run_elab` and `#eval` are not on
   it): the scan is a first filter, and steps 5 to 9 are the checks that count;
   `tools/test_verify_cases.sh` adds declarations with `run_meta` and shows that they catch them;
2. `Decode/Audit.lean`, `DecodeUpstream/Bridge.lean` and `DecodeUpstream/Audit.lean` are the
   current output of their generators `tools/gen_audit.py` and `tools/gen_bridge.py`
   (`verify_generated.py`);
3. the four numerical test programs in `code/` run without a failed assertion and print exactly
   the outputs in `expected/` (`verify_numerics.py`);
4. the dependencies are at the commits of `lake-manifest.json`, and the two announced files are
   unmodified (`tools/check_pins.py`);
5. `lake build` succeeds, and its output mentions neither `sorry` nor an error
   (`tools/check_build_log.py`);
6. `#print axioms` for every theorem of `Decode` shows a subset of `propext`, `Classical.choice`,
   `Quot.sound` (`tools/check_axioms.py`);
7. `lake build DecodeUpstream` succeeds; the only lines of its output that mention `sorry` are
   Lean's two warnings about the announced placeholders and the two lines that print their axioms
   (`sorryAx`, printed for comparison);
8. `#print axioms` for every theorem of `DecodeUpstream/Bridge.lean` shows a subset of the same
   three axioms, and the printed statements agree, up to white space, with the axiom report of
   revision 2 (`reference/axioms_rev2_2026-12-09.log`; `tools/compare_rev3.py`, 84 comparisons):
   the 31 main statements of the bridge and the 7 announced definitions; the 31 main statements of
   `Decode`, its 7 restated definitions and its definitions `Abc2`, `AbcPow`, `searchBound` and
   `searchBound4`, after the restated names are replaced by the announced ones; and, in both
   reports, the dependence of the two announced placeholders on `sorryAx` (4 checks);
9. `leanchecker` replays every compiled module with declarations through Lean's kernel.  If
   `leanchecker` cannot be run, the script stops with exit status 1.

`SKIP_CACHE=1 ./verify.sh` skips the download of the Mathlib build cache.  The outputs of steps 5
to 8 are also written to `logs/run/` (not under version control).

`tools/test_verify_cases.sh` tests `verify.sh` itself in five runs: the repository as it is; an
ill-typed theorem added without the kernel check (only `leanchecker` notices it); a toolchain
without `leanchecker`, with and without the elan proxy (the script must stop); a theorem whose
proof is `sorryAx`, added by a metaprogram (the build output check must stop the script).
`tools/test_checkers.py` runs the checkers of steps 5, 6 and 8 on the outputs in `logs/run/` and on
altered copies of them (a line that mentions `sorry` or an error, a missing success line,
`sorryAx` or an axiom of the author's own in the axiom report, a missing theorem, a changed
statement); each checker must pass on the outputs and reject every altered copy.

**certXiv replay.**  `certxiv.json` lists the two Python checks `verify_generated.py` and
`verify_numerics.py`; both use only the Python standard library and write nothing.  certXiv's
submission guide (https://certxiv.org/submit, read on 10 December 2026) says that such checks run
on Python 3.12, without network, in a read-only sandbox with 512 MB of memory.  They were not run
under Python 3.12.  They were run with Python 3.15.2 and, in the second run below, also with
Python 3.9.6, each time in a read-only copy without network.  In the second run
`tools/check_py_syntax.py` parsed every Python file of the repository with the grammar of
Python 3.12 (the `feature_version` option of Python's parser, which Python's documentation calls
a best-effort check) and found no syntax error; the modules they import are all in the standard
library.  The Lean project at the top level is found by certXiv's search; its replay runs
`lake build`, that is, the default target `Decode`.  The bridge `DecodeUpstream` is not part of
that replay; `verify.sh` builds and checks it.

**Logs.**  `logs/` holds the unedited outputs of two runs on 10 December 2026, each from a fresh
clone with an empty Mathlib cache: of `verify.sh`, of the two Python checks in a read-only copy
without network, of `tools/test_verify_cases.sh` and of `tools/test_checkers.py`.  The first run
was made at commit `a1e013a7d8e3edc55eef858a852ca7c7496526e7` (files at the top of `logs/`), the
second at commit `81fd75fe79ba4ca72378946e6c05c7a9c72824e5`, which changes no Lean file and no
step of `verify.sh` (directory `logs/second_run_2026-12-10/`, which also holds the grammar
check); `logs/README.md` says how each was made.

## Requirements

[elan](https://github.com/leanprover/elan) (it installs Lean 4.33.1 from `lean-toolchain`), git,
python3, and network access for the dependencies and `lake exe cache get`.  In the two runs of
10 December 2026 (`logs/`), from a fresh clone with an empty Mathlib cache, `verify.sh` took
174 and 190 seconds on one macOS arm64 machine; afterwards `.lake/` took 7.6 GiB and the Mathlib
cache 440 MiB.  Times depend on the network.

## Layout

| Path | Content |
| --- | --- |
| `Decode/Hypotheses.lean` | the hypotheses (A) and (I), restated |
| `Decode/Height.lean`, `Sharp.lean`, `SharpReal.lean`, `Decoding.lean`, `Tail.lean` | the proofs |
| `Decode/Audit.lean` | axiom report and main statements of `Decode` (generated) |
| `DecodeUpstream/Bridge.lean` | the bridge to the announced files (generated) |
| `DecodeUpstream/Audit.lean` | axiom report and main statements of the bridge (generated) |
| `verify.sh`, `verify_generated.py`, `verify_numerics.py`, `certxiv.json` | the checks |
| `tools/` | generators, check scripts, tests of `verify.sh` and of the check scripts |
| `code/`, `expected/` | numerical test programs and their recorded outputs |
| `reference/` | the axiom report of revision 2, for step 8 |
| `logs/` | logs of the runs described in `logs/README.md` |

## Provenance of the copied files

Copied unchanged from [andebians/math-experiments](https://github.com/andebians/math-experiments)
at commit `3734de295bea437038445f7f8187409a33ebfe21ae9c1c221689ae7ccd67a734` (the SHA-256 checksums
are printed by `verify.sh`):

* `code/check.py`, `code/check_improved.py`, `code/check_sharp.py`, `code/check_uniqueness.py`
  from `experiments/007/code/`;
* `expected/*_output.txt` from `experiments/007/logs/`;
* `reference/axioms_rev2_2026-12-09.log` from `experiments/007/lean/logs/` (the output of
  `lake env lean Decode/Audit.lean` for revision 2, made on 9 December 2026; the Lean statements
  of revision 3 are those of revision 2).

The proof files come from `experiments/007/lean/Decode/` of revision 3 (commit
`0fa68d6e1923998b9ceea402be69581bb25a891e2b9e91d68c8d35d8f2126a14` of the same repository).  In
revision 4 only their imports, the `open` lines, the names of the hypotheses and the header
comments changed; `git diff 37ec772633a6139cc1a13357dd0aa7dbc9a281b6 -- Decode/Height.lean` and so
on show this.  The restated definitions in `Decode/Hypotheses.lean` are taken from the two
announced files named above.
