# Experiment 007 — conditional bounds in Lean 4

Run lake build from the repository root with Lean 4.33.1 and the pinned Lake manifest. The default Decode target imports the five proof modules. Decode/Audit.lean prints the axioms of the results for inspection.

The abc inequality and the injectivity announcement are explicit hypotheses. This package uses the types and definitions from the pinned statements_12_07 dependency. It does not use the placeholder proofs of the two announcements. The written revision 3 includes a uniqueness remark outside the Lean development.

The Lean files are copied unchanged from https://github.com/andebians/math-experiments/tree/main/experiments/007/lean at revision 0fa68d6e1923998b9ceea402be69581bb25a891e2b9e91d68c8d35d8f2126a14. See the original experiment for the documented successful kernel replays and for computational checks.
