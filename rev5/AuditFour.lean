/-
Experiment 007, revision 5: the four-term theorem of openai/math.

This file is compiled only by `OAI_FOUR=1 ./verify.sh` (step 10), after `tools/fetch_oai.sh` has
fetched the transitive import closure of `OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException`
(850 files of openai/math at the pinned commit) and `lake build OAI` has compiled it.  It prints
the statements of the two theorems of that module, the definition of `DegreeBound`, and the
axioms the two theorems depend on.  No library of this package imports it.

Section 9 of the note uses both theorems in a proof that is checked by hand and is not formalised
here: `minimal_four_term_exception` (a main result of the release, stated in OpenAI's challenge
file `ComparatorChallenges/MinimalFourTermException.lean`) and `curve_degree_bound` (proved in the
same module of the solution; it has no challenge file).
-/
import OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException

#check @OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception
#check @OAI.NumberTheory.Vojta.Unbounded.Four.curve_degree_bound
#print OAI.NumberTheory.Vojta.Unbounded.Four.DegreeBound
#print axioms OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception
#print axioms OAI.NumberTheory.Vojta.Unbounded.Four.curve_degree_bound
