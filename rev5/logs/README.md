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
| `time.txt` | the standard error of `verify.sh` (messages of Lake, of the Mathlib cache tool and of the build of the challenge file, whose six `sorry` warnings are expected: the challenge file states the theorems without proofs), followed by the output of `/usr/bin/time -l` |
| `du.txt` | `du -sh` of `.lake/`, of the Mathlib cache directory and of `oai/` after the run (binary units: `G` is GiB, `M` is MiB); the local path of the cache directory is replaced by a placeholder |
| `build.txt` | the full output of `lake build Decode Decode5 OAI Decode5OAI` |
| `axioms_report5.txt` | the output of `lake env lean Audit5.lean`: the statement and the axioms of each of the 93 theorems of `Decode5` and `Decode5OAI`, the axioms of `log_radical_bound`, and the evaluation of the decoder at −5, …, 5 |
| `build_challenge.txt` | the output of the build of OpenAI's challenge file |
| `leanchecker5.txt` | the output of `leanchecker` for the ten modules of `Decode`, `Decode5` and `Decode5OAI` |
| `leanchecker_oai.txt` | the output of `leanchecker` for the library `OAI`: one line for each of its 569 modules |

The maximum resident set size reported by `/usr/bin/time -l` was 14,703,542,272 bytes. The outputs
of the comparison of the challenge file with the solution module (step 7) are not kept: they
print OpenAI's definitions, and `verify.sh` reproduces them.
