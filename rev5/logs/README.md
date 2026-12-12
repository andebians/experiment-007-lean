# Logs of revision 5

All times are UTC.

## `verify.sh` in a fresh clone, with an empty Mathlib cache (12 December 2026)

The repository was cloned at commit `888594a9c3a4b80b07dfa0ce2094dc6644d5ae7d` into an empty
directory, and `rev5/verify.sh` was run there with the Mathlib cache directory set to a new empty
directory and with the optional kernel replay of OpenAI's library switched on:

    cd rev5
    MATHLIB_CACHE_DIR=<new empty directory> OAI_REPLAY=1 ./verify.sh

The script fetched the 572 pinned files of `openai/math` over the network and checked their
SHA-256 sums, cloned every Lake dependency from its public address, downloaded 8,908 prebuilt
Mathlib files from the public Mathlib cache, compiled the libraries `Decode`, `Decode5`, `OAI`
(the 569 Lean files of OpenAI's effective abc theorem) and `Decode5OAI` from source, and ran
all nine checks. It ended with `== done: all checks passed ==` and exit status 0. The run took
from 20:38:55 to 20:48:57 (601.95 seconds of wall-clock time, with `LEAN_NUM_THREADS=4`), on one
Mac with Apple silicon (macOS, arm64).

The files are in `fresh_clone_2026-12-12/`.

| file | content |
|---|---|
| `clone.txt` | the commit, the time of the clone (20:38:47), the empty output of `git status --porcelain`, and the SHA-256 of `rev5/verify.sh` |
| `verify.log` | the standard output of `verify.sh`, followed by the line `exit status: 0` |
| `time.txt` | the standard error of `verify.sh` (messages of Lake while it clones the dependencies and builds the Mathlib cache tool, and the progress of the download of the Mathlib cache), followed by the output of `/usr/bin/time -l` |
| `du.txt` | `du -sh` of `.lake/`, of the Mathlib cache directory and of `oai/` after the run (binary units: `G` is GiB, `M` is MiB); the local path of the cache directory is replaced by a placeholder |
| `build.txt` | the full output of `lake build Decode Decode5 OAI Decode5OAI` |
| `axioms_report5.txt` | the output of `lake env lean Audit5.lean`: the statement and the axioms of each of the 93 theorems of `Decode5` and `Decode5OAI`, the axioms of `log_radical_bound`, and the evaluation of the decoder at −5, …, 5 |
| `build_challenge.txt` | the output of the build of OpenAI's challenge file, with six `sorry` warnings, which are expected: the challenge file states the theorems without proofs |
| `leanchecker5.txt` | the output of `leanchecker` for the ten modules of `Decode`, `Decode5` and `Decode5OAI` |
| `leanchecker_oai.txt` | the output of `leanchecker` for the library `OAI`: one line for each of its 569 modules |

The maximum resident set size reported by `/usr/bin/time -l` was 14,703,542,272 bytes. The outputs
of the comparison of the challenge file with the solution module (step 7) are not kept: they
print OpenAI's definitions, and `verify.sh` reproduces them.

## `verify.sh` with the four-term theorems, in a fresh clone, with an empty Mathlib cache (12 December 2026)

The repository was cloned at commit `9c1ccc9b9c6641e10d12a86b901ada95827b743a` into an empty
directory, and `rev5/verify.sh` was run there with the Mathlib cache directory set to a new empty
directory, with the optional kernel replay of OpenAI's library, and with OpenAI's two theorems on
four-term equations switched on:

    cd rev5
    MATHLIB_CACHE_DIR=<new empty directory> OAI_FOUR=1 OAI_REPLAY=1 ./verify.sh

The script fetched the 959 pinned files of `openai/math` (the 572 files of `tools/oai_manifest.sha256`
and the 387 files of `tools/oai_four_manifest.sha256`) over the network and checked their SHA-256
sums, cloned every Lake dependency from its public address, downloaded 8,908 prebuilt Mathlib
files from the public Mathlib cache, compiled the libraries `Decode`, `Decode5`, `OAI` (954 Lean
files of OpenAI: the import closures of the effective abc theorem and of the two four-term
theorems) and `Decode5OAI` from source, and ran all ten checks. It ended with
`== done: all checks passed ==` and exit status 0. The run took from 22:05:19 to 22:21:51 (992.86
seconds of wall-clock time, with `LEAN_NUM_THREADS=4`), on the same machine as the first run. The
maximum resident set size reported by `/usr/bin/time -l` was 17,194,860,544 bytes.

The files are in `fresh_clone_four_2026-12-12/`. They have the same meaning as those of the first
run, with these differences.

| file | content |
|---|---|
| `clone.txt` | as for the first run; the clone was made at 22:05:18 |
| `axioms_report5.txt` | as for the first run, for the 102 theorems of `Decode5` and `Decode5OAI` at this commit |
| `build.txt` | as for the first run; its line 537 reports the module `OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.ErrorBounds` as built without any message; `tools/check_build_log5.py` accepts this line, because the word "error" is only in the module name, and prints it (line 64 of `verify.log`) |
| `leanchecker_oai.txt` | one line for each of the 954 modules of the library `OAI` |
| `axioms_four.txt` | the output of `lake env lean AuditFour.lean`: the statements of `minimal_four_term_exception` and `curve_degree_bound` and the definition of `DegreeBound`, and the axioms of the two theorems |
| `build_challenge_four.txt` | the output of the build of OpenAI's challenge file `MinimalFourTermException.lean`, with one `sorry` warning, which is expected: the challenge file states the theorem without proof |

The outputs of the comparisons of the challenge files with the solution modules (steps 7 and 10)
are again not kept.

A first run of the same kind, at commit `d58ce2279d1cf4dd6edc844d9e6fdd9e34616b68`, started at
21:56:19 and stopped at step 5 after 461.10 seconds: the check of the build output then in use,
`../tools/check_build_log.py`, rejects every line that contains the word "error", and it rejected
the line that reports the module `…FiniteObstruction.ErrorBounds` as built. Commit `9c1ccc9` added
`tools/check_build_log5.py`, which exempts exactly the lines of modules built without any message,
and prints them. The logs of that first run are not kept.

Later commits of this repository change only documentation and logs; `git diff 9c1ccc9 -- rev5`
shows which files.
