module

public import Sunflower.Counting

/-! Real-valued forms of the exponent-counting estimates. -/

@[expose] public section

namespace Sunflower

/-- The alphabet-dependent base from Theorem 2 of the manuscript. -/
noncomputable def vectorBase (k D : ℕ) : ℝ :=
  Real.rpow (4 * (k : ℝ) ^ 2) (1 / ((k : ℝ) - 1)) *
    Real.rpow (D : ℝ) (1 - 1 / ((k : ℝ) - 1))

/-- The real-power version of the counting estimate. -/
theorem goodExponents_card_le (k n D : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D) :
    ((goodExponents k n D).card : ℝ) ≤ vectorBase k D ^ n := by
  have hpow : ((goodExponents k n D).card : ℝ) ^ (k - 1) ≤
      (4 * (k : ℝ) ^ 2) ^ n * (D : ℝ) ^ ((k - 2) * n) := by
    exact_mod_cast goodExponents_card_pow_le k n D hk hD
  have hrN : k - 1 ≠ 0 := by omega
  have hr0 : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hr : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hs : ((k - 2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) - 1 := by
    rw [hr, Nat.cast_sub (by omega : 2 ≤ k)]
    norm_num
    ring
  have hroot := Real.rpow_le_rpow (by positivity) hpow (inv_nonneg.mpr hr0.le)
  rw [Real.pow_rpow_inv_natCast (by positivity) hrN] at hroot
  have hD0 : 0 ≤ (D : ℝ) := by positivity
  have hfirst : ((4 * (k : ℝ) ^ 2) ^ n) ^ (((k - 1 : ℕ) : ℝ)⁻¹) =
      ((4 * (k : ℝ) ^ 2) ^ (((k - 1 : ℕ) : ℝ)⁻¹)) ^ n :=
    (Real.rpow_pow_comm (by positivity) _ _).symm
  have hsecond : ((D : ℝ) ^ ((k - 2) * n)) ^ (((k - 1 : ℕ) : ℝ)⁻¹) =
      ((D : ℝ) ^ (1 - (((k - 1 : ℕ) : ℝ)⁻¹))) ^ n := by
    rw [pow_mul, ← Real.rpow_pow_comm (pow_nonneg hD0 (k - 2))]
    congr 1
    rw [← Real.rpow_natCast_mul hD0]
    congr 1
    rw [hs]
    field_simp
  rw [Real.mul_rpow (by positivity) (by positivity), hfirst, hsecond, ← mul_pow] at hroot
  simpa [vectorBase, hr, one_div] using hroot

/-- Any family bounded by the common exponent space satisfies the displayed vector estimate. -/
theorem card_le_vectorBase (k n D M : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D)
    (hM : M ≤ (goodExponents k n D).card) :
    (M : ℝ) ≤ vectorBase k D ^ n := by
  exact (Nat.cast_le.mpr hM).trans (goodExponents_card_le k n D hk hD)

end Sunflower
