# Experiment 007 · Height bounds and rational decoding

**One Lean project at the repository root.** [Lean 4.34.1](lean-toolchain) · [Lake configuration](lakefile.lean) · [Mathlib pin](lake-manifest.json) · [certXiv checks](certxiv.json)

For a rational output z, the project bounds the height of every solution of xⁿ + 3yⁿ = z. Only the small-triple branch uses the large abc cutoff. The finite search is impractical. The executable decoder tests nine outputs and has a restricted completeness guarantee.

## Reproduce the root build

From a clean checkout with elan, Git and Python 3.12, run in the repository root.

```sh
git rev-parse HEAD
lake exe cache get
lake build
LEAN_NUM_THREADS=2 lake env leanchecker -v Decode Decode5 Decode5OAI Cutoffs Audit5 OAI
```

Alternatively, `./verify.sh` runs the Python checks, root build, axiom checks and kernel replay sequentially. With a populated Lake checkout and cache use `SKIP_FETCH=1 ./verify.sh`. The prebuilt Mathlib cache is trusted. Allow enough memory and disk for Mathlib and the 569 upstream modules.

certXiv discovers the only Lean project from the root toolchain and lakefile. The JSON lists the three Python checks. No source download script, nested package, working-directory change or selection of a Lean subfolder is needed. The pinned Mathlib packages still require network access on a fresh machine.

## What the default build checks

| Source | Scope |
| --- | --- |
| [Decode](Decode.lean) | Earlier conditional results and their [audit](Decode/Audit.lean). The proposition `decode` takes HypA and HypI. |
| [Decode5](Decode5.lean) | Maximum-form bounds and [tailDecode](Decode5/Decoder.lean). Every answer is sound for odd n. |
| [Decode5OAI](Decode5OAI.lean) | Applies [log_radical_bound](OAI/NumberTheory/ABC/Effective/Main.lean) to discharge the abc input. The theorem `Formal.tailDecode_formal` requires odd n, 3K₀ < 2ⁿ, 2L + 10 ≤ n and H(z) < 2ᴸ. |
| [Cutoffs](Cutoffs.lean) | Proves the improved sufficient cutoffs for positive levels and for level zero with η = 2/5, including strict comparisons. |
| [Audit5](Audit5.lean) | Prints the upstream axiom list, dependencies for 104 results, selected theorem types and decoder examples. Cutoffs prints six further reports. |

The explicit global injectivity threshold still requires HypI. The four-term application and the conditional argument using effective height data are written arguments. The extended four-term audit and older comparison environment are preserved at [the previous checkout](https://github.com/andebians/experiment-007-lean/tree/da636db55556b4b9a9081818d2be66af11153224/rev5). The [historical comparison files](DecodeUpstream/) are text fixtures for the generator test, outside the current Lean project.

## Verification history

Earlier certXiv declaration records at `15fe6bb5db` cover the conditional development. At `87a37b5f0a8a` the old root passed but the separate project lacked the upstream Main.lean. The [v3 candidate](https://github.com/andebians/experiment-007-lean/tree/2896fc7fd0ebd5656e16141eb0e4c5e9af29168f) bundled the sources. This checkout moves the full proof to the root. A new certXiv replay must identify the exact new commit. Historical logs and Python results establish no new certification tier.

## Provenance of the copied files

The [effective abc sources](OAI/) and [Apache 2.0 licence](OAI/LICENSE) are from [openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). [verify_abc.py](verify_abc.py) compares every file with the [upstream manifest](tools/oai_manifest.sha256), excluding the two challenge inputs from the proof set, and checks the maximum-form numerical output.

The four earlier numerical programs and expected outputs come from [Math Experiments 007](https://github.com/andebians/math-experiments/tree/3734de295bea437038445f7f8187409a33ebfe21ae9c1c221689ae7ccd67a734/experiments/007). For earlier revisions see the [archived project documentation](https://github.com/andebians/experiment-007-lean/blob/87a37b5f0a8a919c267e7ca06941decd8bb69b48/README.md).
