import Lake
open Lake DSL

package decode007 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

-- All proof modules live under the one root package.
@[default_target]
lean_lib Decode where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

lean_lib OAI where
  roots := #[`OAI.NumberTheory.ABC.Effective.Main]
  globs := #[`OAI.+]

@[default_target]
lean_lib Decode5 where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Decode5OAI where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Cutoffs where
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Audit5
