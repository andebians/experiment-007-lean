/-
Experiment 007, revision 4: the two hypotheses (A) and (I), restated in this package.

The note takes two statements that were announced without proof in December 2026 as hypotheses:

* (A) `AbcInequalityRationals.Statement` (file `Statements/AbcInequalityRationals.lean`), an abc
  inequality for coprime natural numbers with explicit constants;
* (I) `FueterPolyaExplicit.Statement` (file `Statements/FueterPolyaExplicit.lean`), the
  injectivity of `(x, y) ↦ x^n + 3 y^n` on `ℚ × ℚ` for every odd `n ≥ T_6(421)`.

Both files are in the public mirror `riccardobrasca/statements_12_07` at the commit pinned in
`lake-manifest.json`.  Each of them also ends with `theorem statement : Statement := sorry`.  Up to
revision 3 the proof files imported the two files.  Lean then reports the two upstream theorems
`statement` as declarations that use `sorry` whenever the package is built, although no theorem of
the package depends on them.

From revision 4 on, the definitions are restated below, in the namespace `Decode007.Hyp`, with
the same bodies as in the announced files, and the proof files import this file instead of the
announced files.  The library `Decode` (the default target) therefore depends on Mathlib only.
The library `DecodeUpstream` (not a default target; `lake build DecodeUpstream`) imports the
announced files at the pinned commit and proves in `DecodeUpstream/Bridge.lean`:

* `Decode007.Hyp.naturalRadical = AbcInequalityRationals.AbcStatement.naturalRadical`,
  `Decode007.Hyp.tower = AbcInequalityRationals.AbcStatement.tower`,
* `Decode007.HypA ↔ AbcInequalityRationals.Statement`,
  `Decode007.HypI ↔ FueterPolyaExplicit.Statement`,

and it restates every theorem of this package in the form of revision 3, with the announced
statements as hypotheses, proved from the theorem of this package.

Nothing here is assumed: `HypA` and `HypI` are definitions of propositions, and every theorem that
uses one of them takes it as an explicit argument.
-/
import Mathlib

namespace Decode007

namespace Hyp

/-- The radical of a natural number: the product of its prime factors (as in the announced file:
`AbcInequalityRationals.AbcStatement.naturalRadical`). -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The abc inequality with exponent `1 + ε` on the radical and constant `K`, for all coprime
positive `a`, `b` with `a + b = c` (as `AbcInequalityRationals.AbcStatement.NaturalInequalityAt`). -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Towers of twos: `tower 0 x = x`, `tower (h + 1) x = 2 ^ tower h x`
(as `AbcInequalityRationals.AbcStatement.tower`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- The abc inequality at every level `n`: exponent `1 + 1/(n+1)`, constant `tower 3 (12 n + 90)`
(as `AbcInequalityRationals.AbcStatement.AbcInequality`). -/
def AbcInequality : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- Injectivity of `(x, y) ↦ x^n + 3 y^n` on `ℚ × ℚ` for every odd `n` with
`(fun x => 2 ^ x)^[6] z ≤ n`
(as `FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom`). -/
def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Hyp

/-- Hypothesis (A) of the note: the announced abc statement
(as `AbcInequalityRationals.Statement`). -/
def HypA : Prop := Hyp.AbcInequality

/-- Hypothesis (I) of the note: the announced injectivity statement
(as `FueterPolyaExplicit.Statement`). -/
def HypI : Prop := Hyp.InjectiveFrom 421

end Decode007
