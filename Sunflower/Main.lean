module

public import Sunflower.VectorBound
public import Sunflower.Reduction
public import Sunflower.Numerical
public import Sunflower.Conjecture

/-!
# The Erdős–Szemerédi sunflower conjecture

This module assembles the unconditional set bound (Theorem 1) and then
removes the constant prefactor to obtain the conjecture in its usual form.
-/

@[expose] public section

namespace Sunflower

/-- **Theorem 1.** A `k`-sunflower-free family on `N` points has size at most
`3 * (2 - 1/(16 k^3))^N`. -/
theorem set_bound (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N)
    (F : Finset (Finset (Fin N))) (hF : SetSunflowerFree k F) :
    (F.card : ℝ) ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ N := by
  have hD : 2 ≤ 16 * k ^ 2 := by nlinarith
  obtain ⟨hC, hCD⟩ := vectorBase_specialized_bounds k hk
  have h := vector_to_set_bound hk hD (vectorBase k (16 * k ^ 2)) hC hCD
    (fun n _ V hV => vector_bound k n (16 * k ^ 2) hk (by omega) V hV) hN F hF
  rw [vectorBase_specialized_div k hk] at h
  exact h.trans (explicit_reduction_bound k N hk)

/-- **The Erdős–Szemerédi sunflower conjecture.** For every `k ≥ 3` there
is a base strictly below `2` which bounds all sunflower-free families on
`N ≥ k - 1` points, without a prefactor. -/
theorem sunflower_conjecture (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧
      ∀ N : ℕ, k - 1 ≤ N → ∀ F : Finset (Finset (Fin N)),
        SetSunflowerFree k F → (F.card : ℝ) ≤ c ^ N := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hcube : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hfracpos : (0 : ℝ) < 1 / (16 * (k : ℝ) ^ 3) := by positivity
  have hfraclt : (1 : ℝ) / (16 * (k : ℝ) ^ 3) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith
  exact absorb_prefactor hk (by linarith) (by linarith)
    (fun N hN F hF => set_bound k N hk hN F hF)

end Sunflower
