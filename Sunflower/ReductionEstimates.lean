module

public import Sunflower.Estimates

/-! Summing the layer bounds in the vector-to-set reduction. -/

open scoped BigOperators

@[expose] public section

namespace Sunflower

/-- Replacing the minimum of an integer and a floor by two geometric terms. -/
theorem power_min_div_le (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (d N s : ℕ) (hd : 0 < d) :
    ρ ^ min s ((N - s) / d) ≤
      ρ ^ s + ρ⁻¹ * (ρ ^ ((d : ℝ)⁻¹)) ^ (N - s) := by
  let y : ℝ := ρ ^ ((d : ℝ)⁻¹)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hρ0.le _
  have hy1 : y ≤ 1 := Real.rpow_le_one hρ0.le hρ1 (by positivity)
  have hypow : y ^ d = ρ := Real.rpow_inv_natCast_pow hρ0.le (by omega)
  have hfloor : ρ ^ ((N - s) / d) ≤ ρ⁻¹ * y ^ (N - s) := by
    have hmul : ρ ^ ((N - s) / d) * ρ ≤ y ^ (N - s) := by
      calc
        ρ ^ ((N - s) / d) * ρ = (y ^ d) ^ ((N - s) / d + 1) := by
          rw [hypow, pow_succ]
        _ = y ^ (d * ((N - s) / d + 1)) := (pow_mul _ _ _).symm
        _ ≤ y ^ (N - s) := pow_le_pow_of_le_one hy0 hy1 (Nat.lt_mul_div_succ _ hd).le
    have hh := (le_div_iff₀ hρ0).mpr hmul
    simpa [div_eq_mul_inv, mul_comm] using hh
  change ρ ^ min s ((N - s) / d) ≤ ρ ^ s + ρ⁻¹ * y ^ (N - s)
  by_cases hs : s ≤ (N - s) / d
  · rw [min_eq_left hs]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right (by omega : (N - s) / d ≤ s)]
    exact hfloor.trans (le_add_of_nonneg_left (pow_nonneg hρ0.le _))

/-- The geometric summation that is the analytic part of Proposition 8. -/
theorem binomial_layer_sum_bound (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (d N : ℕ) (hd : 0 < d) :
    (∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * ρ ^ min s ((N - s) / d)) ≤
      (1 + ρ⁻¹) * (1 + ρ ^ ((d : ℝ)⁻¹)) ^ N := by
  let y : ℝ := ρ ^ ((d : ℝ)⁻¹)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hρ0.le _
  have hy1 : y ≤ 1 := Real.rpow_le_one hρ0.le hρ1 (by positivity)
  have hypow : y ^ d = ρ := Real.rpow_inv_natCast_pow hρ0.le (by omega)
  have hρy : ρ ≤ y := by rw [← hypow]; exact pow_le_of_le_one hy0 hy1 (by omega)
  have hbin1 : (∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * ρ ^ s) = (1 + ρ) ^ N := by
    simpa [add_comm, mul_comm] using (add_pow ρ 1 N).symm
  have hbin2 : (∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * y ^ (N - s)) = (1 + y) ^ N := by
    simpa [mul_comm] using (add_pow 1 y N).symm
  change _ ≤ (1 + ρ⁻¹) * (1 + y) ^ N
  calc
    _ ≤ ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) *
          (ρ ^ s + ρ⁻¹ * y ^ (N - s)) := by
      apply Finset.sum_le_sum
      intro s hs
      apply mul_le_mul_of_nonneg_left (power_min_div_le ρ hρ0 hρ1 d N s hd)
      positivity
    _ = (∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * ρ ^ s) +
        ρ⁻¹ * (∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * y ^ (N - s)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = (1 + ρ) ^ N + ρ⁻¹ * (1 + y) ^ N := by rw [hbin1, hbin2]
    _ ≤ (1 + ρ⁻¹) * (1 + y) ^ N := by
      have hpow : (1 + ρ) ^ N ≤ (1 + y) ^ N := by gcongr
      nlinarith

/-- Layer bounds imply the full-family estimate in Proposition 8. -/
theorem card_le_from_layer_bounds (D N : ℕ) (hD : 2 ≤ D)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (F : Finset (Finset (Fin N)))
    (hlayer : ∀ s : ℕ, s ≤ N →
      ((F.filter (fun S => S.card = s)).card : ℝ) ≤
        (Nat.choose N s : ℝ) * ρ ^ min s ((N - s) / (D - 1))) :
    (F.card : ℝ) ≤ (1 + ρ⁻¹) * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by
  classical
  have hpartition : F.card = ∑ s ∈ Finset.range (N + 1), (F.filter (fun S => S.card = s)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro S hS
    have hcard : S.card ≤ N := by simpa using Finset.card_le_univ S
    exact Finset.mem_range.mpr (by omega)
  have hpartR : (F.card : ℝ) = ∑ s ∈ Finset.range (N + 1), ((F.filter (fun S => S.card = s)).card : ℝ) := by
    exact_mod_cast hpartition
  have hd : 0 < D - 1 := by omega
  have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
  calc
    (F.card : ℝ) = _ := hpartR
    _ ≤ ∑ s ∈ Finset.range (N + 1), (Nat.choose N s : ℝ) * ρ ^ min s ((N - s) / (D - 1)) := by
      apply Finset.sum_le_sum
      intro s hs
      exact hlayer s (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hs))
    _ ≤ (1 + ρ⁻¹) * (1 + ρ ^ (((D - 1 : ℕ) : ℝ)⁻¹)) ^ N :=
      binomial_layer_sum_bound ρ hρ0 hρ1 (D - 1) N hd
    _ = (1 + ρ⁻¹) * (1 + ρ ^ (1 / ((D : ℝ) - 1))) ^ N := by rw [hcast, one_div]

end Sunflower
