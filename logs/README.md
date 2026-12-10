# Logs of revision 4

The files in this directory are unedited outputs of the runs described below; nothing was removed
from them or added to them.  All runs were made on 10 December 2026 (times in UTC) on one machine
(macOS, arm64, Lean 4.33.1 through elan, Python 3.15.2; in section 6 also Python 3.9.6).  The
directory `logs/run/`, which `verify.sh` writes, is not under version control;
`run_2026-12-10/` and `second_run_2026-12-10/run/` are copies of it after the two runs below.

Sections 1 to 4 describe the first run, at commit `a1e013a7d8e3edc55eef858a852ca7c7496526e7`, whose
files are at the top of this directory.  Sections 5 to 9 describe the second run, at commit
`81fd75fe79ba4ca72378946e6c05c7a9c72824e5`, whose files are in `second_run_2026-12-10/`.  That
commit changes no Lean file and no step of `verify.sh`: it corrects docstrings and descriptions
and adds `tools/check_py_syntax.py`.

## 1. `verify.sh` in a fresh clone, with an empty Mathlib cache

The repository was cloned from GitHub at commit `a1e013a7d8e3edc55eef858a852ca7c7496526e7` into
an empty directory, and `verify.sh` was run with `MATHLIB_CACHE_DIR` set to a new empty
directory, so that `lake exe cache get` cloned every dependency from its public address and
downloaded all 8,690 prebuilt Mathlib files from the public Mathlib cache:

    git clone https://github.com/andebians/experiment-007-lean.git
    cd experiment-007-lean
    MATHLIB_CACHE_DIR=<new empty directory> ./verify.sh

| File | Content |
| --- | --- |
| `verify_fresh_clone_2026-12-10_clone.txt` | the commit, the time of the clone (00:42:05), the empty output of `git status --porcelain`, and the SHA-256 of `verify.sh`, `tools/test_verify_cases.sh` and `certxiv.json` |
| `verify_fresh_clone_2026-12-10.log` | the output of `verify.sh` (standard output and standard error), from 00:42:05 to 00:44:59; it ends with `leanchecker: OK` and `== done: all checks passed ==` |
| `verify_fresh_clone_2026-12-10_time.txt` | the output of `/usr/bin/time -p` for the run, and its exit status 0 |
| `verify_fresh_clone_2026-12-10_du.txt` | `du -sh` of `.lake/` and of the cache directory after the run (binary units: `G` is GiB, `M` is MiB) |
| `run_2026-12-10/build.txt`, `build_upstream.txt` | the output of `lake build` and of `lake build DecodeUpstream` |
| `run_2026-12-10/axioms_report.txt`, `axioms_report_upstream.txt` | the output of `lake env lean Decode/Audit.lean` and of `lake env lean DecodeUpstream/Audit.lean` |

## 2. certXiv's Python checks in a read-only copy without network

`python_sandbox_2026-12-10.log`: the two checks of `certxiv.json`, `python3 verify_generated.py`
and `python3 verify_numerics.py`, run in a copy of the same commit (`git archive`) whose files and
directories had no write permission, under macOS `sandbox-exec` with a profile that denies all
network access.  Both passed.  `python_sandbox_2026-12-10_time.txt` holds the output of
`/usr/bin/time -l` for the two runs, written to a separate file.  This only approximates the
sandbox of certXiv (Python 3.12, no network, read-only, 512 MB of memory): the Python version
differs, and no memory limit was set; the maximum resident set sizes reported are 17,039,360 and
39,288,832 bytes.

## 3. Test of `verify.sh` in five runs

`test_verify_cases_2026-12-10.log`: after the run of section 1, in the same clone,
`tools/test_verify_cases.sh ./verify.sh <new directory>` (the cases are described at the top of the
script).  All five runs were as expected: the unchanged repository passes; an ill-typed theorem
added without the kernel check, a toolchain without `leanchecker` (two variants) and a theorem
whose proof is `sorryAx` each make `verify.sh` stop with exit status 1.
`test_verify_cases_2026-12-10_time.txt`: `/usr/bin/time -p` of that run and its exit status.

## 4. Test of the checkers on altered outputs

`test_checkers_2026-12-10.log`: `python3 tools/test_checkers.py logs/run ../tc` in the same clone,
on the outputs of the run of section 1.  The script `tools/test_checkers.py` was added to the
repository in the commit that adds these logs; for the test it was copied into the clone, and the
log prints its SHA-256 and those of the three checkers it tests (unchanged since
`a1e013a7d8e3edc55eef858a852ca7c7496526e7`).  Each checker passed on the unaltered output and
rejected every altered copy (15 of 15 cases as expected).

## 5. Second run: `verify.sh` in a fresh clone, with an empty Mathlib cache

As in section 1, at commit `81fd75fe79ba4ca72378946e6c05c7a9c72824e5`, with a new empty directory
as `MATHLIB_CACHE_DIR`.  The files are in `second_run_2026-12-10/`.

| File | Content |
| --- | --- |
| `clone.txt` | the commit, the time of the clone (01:42:19), the empty output of `git status --porcelain`, and the SHA-256 of `verify.sh`, `tools/test_verify_cases.sh` and `certxiv.json` (the same as in section 1) |
| `verify.log` | the output of `verify.sh` (standard output and standard error), from 01:42:19 to 01:45:29; it ends with `leanchecker: OK` and `== done: all checks passed ==` |
| `time.txt` | the output of `/usr/bin/time -p` for the run, and its exit status 0 |
| `du.txt` | `du -sh` of `.lake/` and of the cache directory after the run (binary units) |
| `run/build.txt`, `run/build_upstream.txt`, `run/axioms_report.txt`, `run/axioms_report_upstream.txt` | as in section 1 |

## 6. certXiv's Python checks under two interpreters

`second_run_2026-12-10/python_sandbox.log`: as in section 2, in a read-only copy of the same commit
(`git archive`) under `sandbox-exec` with a profile that denies all network access, but each of
the two checks was run twice, under Python 3.15.2 (Homebrew) and under Python 3.9.6 (the
`python3` of macOS).  All four runs passed.  `second_run_2026-12-10/python_sandbox_time.txt` holds
the output of `/usr/bin/time -l` for the four runs: at most 11.40 seconds and 38,797,312 bytes of
maximum resident set size.  Neither interpreter is the Python 3.12 that certXiv's submission
guide (https://certxiv.org/submit, read on 10 December 2026) names for its replay.

## 7. Grammar check against Python 3.12

`second_run_2026-12-10/python312_syntax.log`: in the clone of section 5,
`python3 tools/check_py_syntax.py 3.12 $(git ls-files '*.py')`.  The script parses each of the
15 Python files of the repository with `ast.parse(..., feature_version=(3, 12))` of Python 3.15.2
and lists the modules they import.  No file has a syntax error, and all imported modules are in
the standard library.  Python's documentation calls `feature_version` a best-effort attempt: the
check does not show that Python 3.12 accepts the files, and the files were not run under
Python 3.12.

## 8. Second run: test of `verify.sh` in five runs

`second_run_2026-12-10/test_verify_cases.log` and `test_verify_cases_time.txt`: as in section 3,
in the clone of section 5.  All five runs were as expected.

## 9. Second run: test of the checkers on altered outputs

`second_run_2026-12-10/test_checkers.log` and `test_checkers_exit.txt`:
`python3 tools/test_checkers.py logs/run ../tc` in the clone of section 5, on the outputs of that
run; the script is part of the commit.  Each checker passed on the unaltered output (5 cases) and
rejected every altered copy made for it (10 in all): 15 of 15 cases as expected.
