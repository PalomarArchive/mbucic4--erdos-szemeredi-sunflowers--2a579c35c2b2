module

public import Sunflower.ReductionEstimates

/-! The explicit parameter choice in Theorem 1. -/

@[expose] public section

namespace Sunflower

/-- The ratio `C / D` when `D = 16 k²`. -/
noncomputable def specializedRatio (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (((k - 1 : ℕ) : ℝ)⁻¹)

/-- The chosen ratio is between one half and one. -/
theorem specializedRatio_bounds (k : ℕ) (hk : 3 ≤ k) :
    (1 / 2 : ℝ) ≤ specializedRatio k ∧ specializedRatio k < 1 := by
  have hr : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have h0 : 0 ≤ specializedRatio k := Real.rpow_nonneg (by norm_num) _
  have hp : specializedRatio k ^ (k - 1) = (1 / 4 : ℝ) :=
    Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  constructor
  · apply le_of_pow_le_pow_left₀ (n := k - 1) (by omega) h0
    rw [hp]
    calc
      (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 4 : ℝ) := by norm_num
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hr)

/-- The natural-log saving is at least `1 / k`. -/
theorem specializedRatio_log_le (k : ℕ) (hk : 3 ≤ k) :
    Real.log (specializedRatio k) ≤ -1 / (k : ℝ) := by
  have hb := specializedRatio_bounds k hk
  have h0 : 0 < specializedRatio k := by linarith [hb.1]
  have hn : Real.log (specializedRatio k) ≤ 0 := Real.log_nonpos h0.le hb.2.le
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hp : specializedRatio k ^ (k - 1) = (1 / 4 : ℝ) :=
    Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hlog : ((k - 1 : ℕ) : ℝ) * Real.log (specializedRatio k) = -Real.log 4 := by
    rw [← Real.log_pow, hp, Real.log_div (by norm_num) (by norm_num)]
    simp
  have hlog4 : 1 ≤ Real.log 4 := by
    apply le_of_lt
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    linarith [Real.exp_one_lt_three]
  apply (le_div_iff₀ hk0).mpr
  rw [hr] at hlog
  nlinarith

/-- An elementary exponential estimate used to obtain an explicit rational saving. -/
theorem exp_neg_inv_le (a : ℝ) (ha : 0 < a) :
    Real.exp (-1 / a) ≤ 1 - 1 / (1 + a) := by
  have hp : 0 < 1 + 1 / a := by positivity
  have he : 1 + 1 / a ≤ Real.exp (1 / a) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / a)
  calc
    Real.exp (-1 / a) = 1 / Real.exp (1 / a) := by simp [neg_div, Real.exp_neg, one_div]
    _ ≤ 1 / (1 + 1 / a) := one_div_le_one_div_of_le hp he
    _ = 1 - 1 / (1 + a) := by field_simp; ring

/-- The block root of the chosen ratio has the saving in the main theorem. -/
theorem specializedRatio_root_le (k : ℕ) (hk : 3 ≤ k) :
    specializedRatio k ^ (1 / (((16 * k ^ 2 : ℕ) : ℝ) - 1)) ≤
      1 - 1 / (16 * (k : ℝ) ^ 3) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hD0 : 0 < (16 : ℝ) * (k : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg (k : ℝ)]
  have ha : 0 < (k : ℝ) * (16 * (k : ℝ) ^ 2 - 1) := mul_pos hk0 hD0
  have hρ0 : 0 < specializedRatio k := by have hb := (specializedRatio_bounds k hk).1; linarith
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  calc
    specializedRatio k ^ (1 / (16 * (k : ℝ) ^ 2 - 1)) =
        Real.exp (Real.log (specializedRatio k) * (1 / (16 * (k : ℝ) ^ 2 - 1))) :=
      Real.rpow_def_of_pos hρ0 _
    _ ≤ Real.exp ((-1 / (k : ℝ)) * (1 / (16 * (k : ℝ) ^ 2 - 1))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (specializedRatio_log_le k hk) (by positivity)
    _ = Real.exp (-1 / ((k : ℝ) * (16 * (k : ℝ) ^ 2 - 1))) := by congr 1; field_simp
    _ ≤ 1 - 1 / (1 + (k : ℝ) * (16 * (k : ℝ) ^ 2 - 1)) := exp_neg_inv_le _ ha
    _ ≤ 1 - 1 / (16 * (k : ℝ) ^ 3) := by
      have hden : 1 + (k : ℝ) * (16 * (k : ℝ) ^ 2 - 1) ≤ 16 * (k : ℝ) ^ 3 := by nlinarith
      have hh := one_div_le_one_div_of_le (by positivity : 0 < 1 + (k : ℝ) * (16 * (k : ℝ) ^ 2 - 1)) hden
      linarith

/-- Rewriting the vector estimate as an alphabet size times a saving ratio. -/
theorem vectorBase_eq_ratio_power (k D : ℕ) (hD : 0 < D) :
    vectorBase k D = (D : ℝ) *
      ((4 * (k : ℝ) ^ 2) / D) ^ (1 / ((k : ℝ) - 1)) := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold vectorBase
  change (4 * (k : ℝ) ^ 2) ^ (1 / ((k : ℝ) - 1)) *
    (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) = _
  rw [Real.rpow_sub hDR, Real.rpow_one,
    Real.div_rpow (by positivity) hDR.le]
  ring

/-- The exact ratio for the chosen alphabet size. -/
theorem vectorBase_specialized (k : ℕ) (hk : 3 ≤ k) :
    vectorBase k (16 * k ^ 2) = ((16 * k ^ 2 : ℕ) : ℝ) * specializedRatio k := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [vectorBase_eq_ratio_power k (16 * k ^ 2) (by positivity)]
  have hratio : (4 * (k : ℝ) ^ 2) / (((16 * k ^ 2 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by
    push_cast
    field_simp
    norm_num
  rw [hratio]
  congr 1
  simp only [specializedRatio, hr, one_div]

/-- The quotient form used in Proposition 8. -/
theorem vectorBase_specialized_div (k : ℕ) (hk : 3 ≤ k) :
    vectorBase k (16 * k ^ 2) / (((16 * k ^ 2 : ℕ) : ℝ)) = specializedRatio k := by
  have hk0 : 0 < k := by omega
  have hD : (((16 * k ^ 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [vectorBase_specialized k hk]
  exact mul_div_cancel_left₀ _ hD

/-- The chosen vector bound meets the hypotheses of the set reduction. -/
theorem vectorBase_specialized_bounds (k : ℕ) (hk : 3 ≤ k) :
    1 ≤ vectorBase k (16 * k ^ 2) ∧
      vectorBase k (16 * k ^ 2) < ((16 * k ^ 2 : ℕ) : ℝ) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hDR : (2 : ℝ) ≤ ((16 * k ^ 2 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hb := specializedRatio_bounds k hk
  rw [vectorBase_specialized k hk]
  constructor <;> nlinarith [hb.1, hb.2]

/-- The explicit scalar inequality at the end of the proof of Theorem 1. -/
theorem explicit_reduction_bound (k N : ℕ) (hk : 3 ≤ k) :
    (1 + (specializedRatio k)⁻¹) *
        (1 + specializedRatio k ^ (1 / (((16 * k ^ 2 : ℕ) : ℝ) - 1))) ^ N ≤
      3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ N := by
  have hb := specializedRatio_bounds k hk
  have hρ0 : 0 < specializedRatio k := by linarith [hb.1]
  have hinv : (specializedRatio k)⁻¹ ≤ (2 : ℝ) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb.1
    simpa [one_div] using h
  have hbase : 1 + specializedRatio k ^ (1 / (((16 * k ^ 2 : ℕ) : ℝ) - 1)) ≤
      2 - 1 / (16 * (k : ℝ) ^ 3) := by
    linarith [specializedRatio_root_le k hk]
  calc
    _ ≤ 3 * (1 + specializedRatio k ^ (1 / (((16 * k ^ 2 : ℕ) : ℝ) - 1))) ^ N := by
      apply mul_le_mul_of_nonneg_right (by linarith : 1 + (specializedRatio k)⁻¹ ≤ 3)
      positivity
    _ ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ N := by gcongr

end Sunflower
