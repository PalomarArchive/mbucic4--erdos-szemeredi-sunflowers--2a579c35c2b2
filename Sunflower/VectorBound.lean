module

public import Sunflower.Tensor
public import Sunflower.GridExpansion
public import Sunflower.Estimates

/-! # The vector sunflower theorem -/

@[expose] public section

namespace Sunflower

/-- If the alphabet is smaller than the low-degree threshold, every exponent
vector is in the common exponent space. -/
theorem goodExponents_eq_univ_of_small {m n D : ℕ} (hm : 0 < m) (hD : D ≤ m) :
    goodExponents (m + 1) n D = Finset.univ := by
  classical
  apply Finset.filter_eq_self.mpr
  intro d _
  have hfilter : (Finset.univ.filter (fun r : Fin n => (d r).val < m)) =
      Finset.univ := by
    apply Finset.filter_eq_self.mpr
    intro r _
    exact lt_of_lt_of_le (d r).isLt hD
  simp only [Nat.add_sub_cancel, hfilter, Finset.card_univ, Fintype.card_fin]
  simpa using Nat.mul_le_mul_right n hm

/-- The common exponent space bounds every vector-sunflower-free family. -/
theorem vector_card_le_goodExponents (k n D : ℕ) (hk : 3 ≤ k)
    (V : Finset (Fin n → Fin D)) (hV : VectorSunflowerFree k V) :
    V.card ≤ (goodExponents k n D).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : 2 ≤ m := by omega
  by_cases hD : m ≤ D
  · obtain ⟨q, _, hq, ⟨E⟩⟩ := exists_lowExpansion hm hD
    exact card_le_goodExponents_of_expansion (by omega) q hq E V hV
  · rw [goodExponents_eq_univ_of_small (by omega : 0 < m) (by omega : D ≤ m)]
    exact Finset.card_le_univ V

/-- **Theorem 2, integral-power form.** The formalization also permits `n=0`. -/
theorem vector_card_pow_bound (k n D : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : VectorSunflowerFree k V) :
    V.card ^ (k - 1) ≤ (4 * k ^ 2) ^ n * D ^ ((k - 2) * n) := by
  exact (Nat.pow_le_pow_left (vector_card_le_goodExponents k n D hk V hV) _).trans
    (goodExponents_card_pow_le k n D hk hD)

/-- **Theorem 2.** Every vector-sunflower-free family has the asserted
power-saving bound in the alphabet size. -/
theorem vector_bound (k n D : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : VectorSunflowerFree k V) :
    (V.card : ℝ) ≤ vectorBase k D ^ n := by
  exact card_le_vectorBase k n D V.card hk hD
    (vector_card_le_goodExponents k n D hk V hV)

end Sunflower
