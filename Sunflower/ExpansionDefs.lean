module

public import Mathlib

/-! # Finite polynomial expansions with a low exponent -/

@[expose] public section

namespace Sunflower

open scoped BigOperators

/-- A finite expansion of a local tester into monomials.  Each term has a
low exponent in one of the last `m` variables.  Different terms need not
have different exponent vectors. -/
structure LowExpansion (m D : ℕ) (q : (Fin (m + 1) → Fin D) → ℚ) where
  Term : Type
  [fintypeTerm : Fintype Term]
  coefficient : Term → ℚ
  exponent : Term → Fin (m + 1) → Fin D
  low : ∀ t, ∃ i : Fin m, (exponent t i.succ).val < m
  expand : ∀ a, q a = ∑ t, coefficient t *
    ∏ i, ((a i).val : ℚ) ^ (exponent t i).val

attribute [instance] LowExpansion.fintypeTerm

end Sunflower
