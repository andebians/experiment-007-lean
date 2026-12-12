# Experiment 007, revision 5 — the maximum form of OpenAI's formal effective abc theorem

This directory is a separate Lake package.  It holds the Lean development of revision 5 of the
note of experiment 007
([andebians/math-experiments, `experiments/007`](https://github.com/andebians/math-experiments/tree/main/experiments/007)).
The package of revisions 2 to 4 at the root of this repository is not changed: its toolchain
(Lean 4.33.1), its default target `Decode` and its `verify.sh` are as before, and a replay of the
repository with `lake build` at the root compiles exactly what it compiled for revision 4.

## What is new

On 11 December 2026 OpenAI released, in [openai/math](https://github.com/openai/math), the
manuscripts "The abc conjecture" and "Vojta's conjecture and strong Bombieri–Lang" together with
Lean proofs.  This package uses exactly one theorem of that repository, at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, file `lean/OAI/NumberTheory/ABC/Effective/Main.lean`:

```lean
theorem OAI.NumberTheory.ABC.Effective.log_radical_bound :
    ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (heightThreshold η : ℝ) ≤ Real.log c → (1 - η) * Real.log c < Real.log (radical (a * b * c))
```

with `heightThreshold η = 2 ^ (d ^ 3)`, `d = 2 ^ (s ^ 50)`, `s = 2 ^ ⌈64000 / η⌉₊`.  It is an abc
inequality of *maximum form*: above a threshold, `c` is bounded by a power of `rad(abc)` with no
constant.  From it:

* **`Decode5`** (imports Mathlib and the revision-4 files only; 49 theorems).  A generic
  maximum-form statement `AbcMax j K`: every coprime `a + b = c` has `c ≤ K` or
  `c^(j+1) ≤ rad(abc)^(j+2)`.  Under it, for a primitive representation `(a/q, b/q)` of a preimage
  of `z`, `M = max(|a|, |b|, q)` and `H` the height of `z`: `M^n ≤ 3KH` or
  `M^(n(j+1)) ≤ 3^(j+2) |num z| H^(j+1) M^(3j+6)` (`maxform_main_case`, `maxform_bound`); separate
  bounds for numerators and denominator in the first branch, and `M^n ≤ 4H` when `3K < 2^n`;
  for `ε = 1`: `M^n ≤ 3KH` or `M^(n-6) ≤ 9H²`, and the real form
  `M ≤ max((3KH)^(1/n), (9H²)^(1/(n-6)))` for `n ≥ 7` (`eps_one`, `eps_one_real`); the cases
  `n = 4, 5, 6` (`four_max`, `five_max`, `six_max`); the box `max(3KH, 9H²)` (`image_iff_maxBox`);
  the values of bounded height and their uniqueness (`small_preimage_explicit_j`,
  `preimage_unique_explicit_j`); and a computable decoder `tailDecode : ℚ → Option (ℚ × ℚ)` with
  its correctness theorems (`tailDecode_sound`, `tailDecode_complete`, `tailDecode_spec`).
* **`Decode5OAI`** (imports `Decode5` and OpenAI's theorem; 44 theorems, namespace
  `Decode007.Formal`).  `abcMax_formal : AbcMax j (Kf j)` with
  `Kf j = cutoff (1/(j+1)) = 3 ^ 2 ^ 2 ^ (3 · 2 ^ (3200000 (j+3)))`; `Kf j ≤ tower 6 (10^15 (j+2))`,
  the threshold of Theorem A of the manuscript (`Kf_le_tower`, `abcMax_theoremA`); and
  `tower 3 (12j + 90) < Kf j`, so the constants of hypothesis (A) of revision 4 are **not**
  implied (`Kf_gt_announced`).  All theorems of `Decode5` and the generic theorems of revision 4
  are then instantiated without hypothesis, e.g. `eps_one_real_formal`, `eps_one_real_theoremA`,
  `image_iff_box_formal`, `preimage_unique_formal_j`, `tailDecode_formal`.  In the range of
  hypothesis (I) (odd `n ≥ T_6(421)`), `injective_low_height_formal` gives uniqueness for heights
  below `2^((n-10)/2)` without any hypothesis, and `decode_formal` gives decoding of all values
  under (I) alone.

Hypothesis (I) itself is not removed; see the note, Section "Hypothesis (I) and the companion
manuscript".  The thresholds are towers, and no bound here can be used in a computation.

## Trust base

The theorems of `Decode5OAI` are theorems of Lean and Mathlib.  `#print axioms` shows only
`propext`, `Classical.choice` and `Quot.sound` (or a subset) for every theorem of `Decode5` and
`Decode5OAI` and for `log_radical_bound`.  They hold if the Lean kernel and these axioms are
sound and the Mathlib build cache (downloaded by `lake exe cache get`, not replayed) is a faithful
compilation of Mathlib.  They do not depend on the manuscripts.  The manuscripts are proof
releases of 11 December 2026, not refereed publications.

## How it is checked

`./verify.sh` in this directory (exit status 0 and last line `== done: all checks passed ==`):

1. scan of the new Lean sources for `sorry`, `axiom`, `native_decide`, `opaque` and other
   constructs (`../tools/scan_forbidden.py`);
2. `Audit5.lean` is the current output of `tools/gen_audit5.py`;
3. `code/check_maxform.py` prints exactly `expected/check_maxform_output.txt` (collision search,
   least heights, the two branches with `K = 1`, the lower bound, exponents, threshold sizes);
4. `tools/fetch_oai.sh` fetches the 572 files listed in `tools/oai_manifest.sha256` from
   openai/math at the pinned commit (the 569 Lean files of the import closure of `Main.lean`, the
   challenge file and its configuration, the licence) and checks their SHA-256 sums;
   `lake exe cache get`; `tools/check_pins5.py` checks the pins;
5. `lake build Decode Decode5 OAI Decode5OAI` (the revision-4 files compiled with this
   toolchain, the new libraries, OpenAI's closure); the output must mention neither `sorry` nor an
   error;
6. the axiom report `Audit5.lean` (every theorem of `Decode5` and `Decode5OAI`, and
   `log_radical_bound`), checked by `../tools/check_axioms.py`;
7. `tools/compare_challenge.py`: OpenAI's challenge file `ComparatorChallenges/EffectiveABC.lean`
   (the six theorems with `sorry`) and the solution module print identical statements and
   definitions with `pp.all` (a portable substitute for OpenAI's comparator, which needs Linux);
8. `leanchecker` replays the ten compiled modules of `Decode`, `Decode5` and `Decode5OAI`;
9. with `OAI_REPLAY=1`: `leanchecker` replays the 569 modules of OpenAI's closure (about
   11 minutes and 28 GB of memory on the machine of the recorded run).

`SKIP_FETCH=1 ./verify.sh` skips the downloads (the files are still checked).  The logs of the
recorded runs are in `logs/` (see `logs/README.md`).

**Not checked:** Mathlib was not replayed by the kernel; OpenAI's comparator was not run; the
formalisation of the companion manuscript (`ComparatorChallenges/EffectiveVojta.lean`, solution
module `OAI.NumberTheory.EffectiveVojta.SolverTheorems`) was not built; the hand-checked parts of
the note (among them the conditional injectivity argument) are not formalised; one platform
(macOS arm64) was used.

## Requirements

elan (it installs Lean 4.34.1 from `lean-toolchain`), git, python3, and network access for the
files of openai/math, the Mathlib packages and the Mathlib cache.

## Layout

| Path | Content |
| --- | --- |
| `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` | the package (Mathlib pinned at the commit used by openai/math) |
| `Decode5/MaxForm.lean`, `Decode5/Tail.lean`, `Decode5/Decoder.lean` | results under `AbcMax j K` |
| `Decode5OAI.lean` | the bridge to `log_radical_bound` and the unconditional results |
| `Audit5.lean` | axiom report and main statements (generated by `tools/gen_audit5.py`) |
| `verify.sh`, `tools/` | the checks; `tools/oai_manifest.sha256` (files of openai/math), `tools/oai_manuscripts.sha256` (the two manuscripts, PDF and TeX source, at the pinned commit) |
| `code/`, `expected/` | numerical test program and its recorded output |
| `logs/` | logs of the recorded runs |

The files of openai/math are licensed under the Apache License 2.0.  They are fetched into `oai/`
by `tools/fetch_oai.sh` and are not part of this repository.
