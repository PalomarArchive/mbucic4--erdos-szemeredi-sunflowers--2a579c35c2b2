module

public import Mathlib

/-! Counting exponent vectors with many low coordinates. -/

open scoped BigOperators

namespace Sunflower

/-- Exponent vectors that have at least `n / (k - 1)` low coordinates. -/
@[expose] public def goodExponents (k n D : ℕ) : Finset (Fin n → Fin D) :=
  Finset.univ.filter (fun d =>
    n ≤ (k - 1) * (Finset.univ.filter (fun r => (d r).val < k - 1)).card)

/-- The number of coordinates below the threshold `m`. -/
@[expose] public def lowCount {n D : ℕ} (m : ℕ) (d : Fin n → Fin D) : ℕ :=
  (Finset.univ.filter (fun r => (d r).val < m)).card

/-- A weighted counting bound with all exponents integral. -/
public theorem weighted_card_bound {α : Type*} [Fintype α]
    (F : Finset α) (q : α → ℕ) (r n : ℕ) (hr : 0 < r)
    (t : ℝ) (ht : 1 ≤ t) (hF : ∀ d ∈ F, n ≤ r * q d) :
    (F.card : ℝ) ^ r * t ^ n ≤ (∑ d : α, t ^ q d) ^ r := by
  classical
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  by_cases hne : F.Nonempty
  · obtain ⟨a, ha, hmin⟩ := F.exists_min_image q hne
    have hsum : (F.card : ℝ) * t ^ q a ≤ ∑ d : α, t ^ q d := by
      calc
        (F.card : ℝ) * t ^ q a = ∑ _d ∈ F, t ^ q a := by simp
        _ ≤ ∑ d ∈ F, t ^ q d := by
          exact Finset.sum_le_sum (fun d hd => pow_le_pow_right₀ ht (hmin d hd))
        _ ≤ ∑ d : α, t ^ q d := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
            (fun d _ _ => pow_nonneg ht0 (q d))
    calc
      (F.card : ℝ) ^ r * t ^ n ≤ (F.card : ℝ) ^ r * t ^ (r * q a) := by
        gcongr
        exact hF a ha
      _ = ((F.card : ℝ) * t ^ q a) ^ r := by rw [mul_pow, ← pow_mul, Nat.mul_comm (q a) r]
      _ ≤ (∑ d : α, t ^ q d) ^ r := by gcongr
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [he, Finset.card_empty, Nat.cast_zero, zero_pow (Nat.ne_of_gt hr), zero_mul]
    positivity

/-- The weighted enumerator factors one coordinate at a time. -/
public theorem lowCount_enumerator (m n D : ℕ) (t : ℝ) :
    (∑ d : Fin n → Fin D, t ^ lowCount m d) =
      (∑ x : Fin D, if x.val < m then t else 1) ^ n := by
  classical
  have he (d : Fin n → Fin D) :
      t ^ lowCount m d = ∏ i : Fin n, if (d i).val < m then t else 1 := by
    simp [lowCount, Finset.prod_ite]
  simp_rw [he]
  rw [← Fintype.prod_sum (fun (_i : Fin n) (x : Fin D) => if x.val < m then t else 1)]
  simp

/-- There are at most `m` alphabet letters below `m`. -/
public theorem low_letters_card_le (m D : ℕ) :
    (Finset.univ.filter (fun x : Fin D => x.val < m)).card ≤ m := by
  classical
  let f : {x : Fin D // x ∈ Finset.univ.filter (fun x : Fin D => x.val < m)} → Fin m :=
    fun x => ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Fin.ext
    have hh := congrArg (fun y : Fin m => y.val) h
    exact hh
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f hf

/-- A convenient upper bound on one coordinate of the weighted enumerator. -/
public theorem single_weight_sum_le (m D : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ x : Fin D, if x.val < m then t else 1) ≤ (D : ℝ) + m * t := by
  classical
  have hlow := low_letters_card_le m D
  have hhigh := Finset.card_filter_le (Finset.univ : Finset (Fin D))
    (fun x : Fin D => ¬ x.val < m)
  simp only [Finset.card_univ, Fintype.card_fin] at hhigh
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlowR : ((Finset.univ.filter (fun x : Fin D => x.val < m)).card : ℝ) ≤ m := by exact_mod_cast hlow
  have hhighR : ((Finset.univ.filter (fun x : Fin D => ¬ x.val < m)).card : ℝ) ≤ D := by exact_mod_cast hhigh
  nlinarith

/-- A polynomial weighted bound for the exponent family. -/
public theorem goodExponents_weighted (k n D : ℕ) (hk : 2 ≤ k)
    (t : ℝ) (ht : 1 ≤ t) :
    ((goodExponents k n D).card : ℝ) ^ (k - 1) * t ^ n ≤
      ((D : ℝ) + (k - 1 : ℕ) * t) ^ (n * (k - 1)) := by
  classical
  have h := weighted_card_bound (goodExponents k n D) (lowCount (k - 1))
    (k - 1) n (by omega) t ht (by
      intro d hd
      exact (Finset.mem_filter.mp hd).2)
  rw [lowCount_enumerator] at h
  calc
    ((goodExponents k n D).card : ℝ) ^ (k - 1) * t ^ n ≤
        ((∑ x : Fin D, if x.val < k - 1 then t else 1) ^ n) ^ (k - 1) := h
    _ ≤ (((D : ℝ) + (k - 1 : ℕ) * t) ^ n) ^ (k - 1) := by
      gcongr
      exact single_weight_sum_le (k - 1) D t (by linarith)
    _ = ((D : ℝ) + (k - 1 : ℕ) * t) ^ (n * (k - 1)) := by rw [pow_mul]

/-- The elementary estimate behind the usual multiplicative Chernoff argument. -/
public theorem weighted_count_estimate (m n D A : ℕ) (hm : 0 < m) (hD : 0 < D)
    (hcard : A ≤ D ^ n)
    (hweight : ∀ t : ℝ, 1 ≤ t →
      (A : ℝ) ^ m * t ^ n ≤ ((D : ℝ) + m * t) ^ (n * m)) :
    A ^ m ≤ (4 * m ^ 2) ^ n * D ^ ((m - 1) * n) := by
  have hm' : m = (m - 1) + 1 := by omega
  have hmn : n * m = (m - 1) * n + n := by
    calc
      n * m = n * ((m - 1) + 1) := congrArg (n * ·) hm'
      _ = (m - 1) * n + n := by ring
  by_cases hsmall : D ≤ 4 * m ^ 2
  · calc
      A ^ m ≤ (D ^ n) ^ m := Nat.pow_le_pow_left hcard _
      _ = D ^ n * D ^ ((m - 1) * n) := by rw [← pow_mul, hmn, pow_add]; ring
      _ ≤ (4 * m ^ 2) ^ n * D ^ ((m - 1) * n) := by gcongr
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
    have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
    have hm2R : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hmR
    have hlarge : m ^ 2 ≤ D := by omega
    have hlargeR : (m : ℝ) ^ 2 ≤ D := by exact_mod_cast hlarge
    let t : ℝ := D / (m : ℝ) ^ 2
    have ht : 1 ≤ t := by
      dsimp [t]
      exact (le_div_iff₀ hm2R).mpr (by simpa using hlargeR)
    have hbase : (D : ℝ) + m * t = D * (1 + (m : ℝ)⁻¹) := by
      dsimp [t]
      field_simp
    have hexp : (1 + (m : ℝ)⁻¹) ^ m ≤ (4 : ℝ) := by
      have hh := Real.one_add_inv_pow_le_exp (n := m)
      linarith [Real.exp_one_lt_three]
    have hbound : (A : ℝ) ^ m * t ^ n ≤ (D : ℝ) ^ (n * m) * 4 ^ n := by
      calc
        (A : ℝ) ^ m * t ^ n ≤ ((D : ℝ) + m * t) ^ (n * m) := hweight t ht
        _ = (D : ℝ) ^ (n * m) * ((1 + (m : ℝ)⁻¹) ^ m) ^ n := by
          rw [hbase, mul_pow, ← pow_mul]
          congr 1
          rw [Nat.mul_comm n m]
        _ ≤ (D : ℝ) ^ (n * m) * 4 ^ n := by gcongr
    dsimp [t] at hbound
    rw [div_pow, ← mul_div_assoc] at hbound
    have hmul : (A : ℝ) ^ m * D ^ n ≤
        (D : ℝ) ^ (n * m) * 4 ^ n * ((m : ℝ) ^ 2) ^ n :=
      (div_le_iff₀ (pow_pos hm2R n)).mp hbound
    have hfinal : (A : ℝ) ^ m ≤ (4 * (m : ℝ) ^ 2) ^ n * D ^ ((m - 1) * n) := by
      apply le_of_mul_le_mul_right (a := (D : ℝ) ^ n)
      calc
        (A : ℝ) ^ m * D ^ n ≤
            (D : ℝ) ^ (n * m) * 4 ^ n * ((m : ℝ) ^ 2) ^ n := hmul
        _ = ((4 * (m : ℝ) ^ 2) ^ n * D ^ ((m - 1) * n)) * D ^ n := by
          rw [hmn, pow_add, mul_pow]
          ring
      exact pow_pos hDR n
    exact_mod_cast hfinal

/-- An integral-power form of the manuscript's exponent-counting estimate. -/
public theorem goodExponents_card_pow_le (k n D : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D) :
    (goodExponents k n D).card ^ (k - 1) ≤
      (4 * k ^ 2) ^ n * D ^ ((k - 2) * n) := by
  have hcard : (goodExponents k n D).card ≤ D ^ n := by
    calc
      _ ≤ (Finset.univ : Finset (Fin n → Fin D)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = D ^ n := by simp
  have h := weighted_count_estimate (k - 1) n D (goodExponents k n D).card
    (by omega) (by omega) hcard (fun t ht => goodExponents_weighted k n D (by omega) t ht)
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at h
  calc
    _ ≤ (4 * (k - 1) ^ 2) ^ n * D ^ ((k - 2) * n) := h
    _ ≤ (4 * k ^ 2) ^ n * D ^ ((k - 2) * n) := by gcongr; omega

end Sunflower
