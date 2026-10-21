module

public import Mathlib

public section

open scoped BigOperators
open Finset Polynomial

namespace Sunflower
namespace Interpolation

noncomputable section

/-- The first `m` entries of a sequence are pairwise distinct. -/
def PrefixDistinct (a : ℕ → ℚ) (m : ℕ) : Prop :=
  ∀ i, i < m → ∀ j, j < m → a i = a j → i = j

/-- Equality with the distinguished first entry. -/
def delta (a : ℕ → ℚ) (i : ℕ) : ℚ := if a i = a 0 then 1 else 0

/-- Interpolate the distinguished-value indicator at the previous entries. -/
def poly (a : ℕ → ℚ) (h : ℕ) : Polynomial ℚ :=
  ∏ i ∈ range h, (X - C (a (i + 1))) * C ((a 0 - a (i + 1))⁻¹)

/-- The residual after extracting the first `h` low-degree terms. -/
def residual (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | h + 1 => residual a h * (delta a (h + 1) - (poly a h).eval (a (h + 1)))

lemma prefixDistinct_mono {a : ℕ → ℚ} {m n : ℕ}
    (h : PrefixDistinct a n) (hmn : m ≤ n) : PrefixDistinct a m := by
  intro i hi j hj hij
  exact h i (lt_of_lt_of_le hi hmn) j (lt_of_lt_of_le hj hmn) hij

lemma prefixDistinct_succ {a : ℕ → ℚ} {m : ℕ} :
    PrefixDistinct a (m + 1) ↔
      PrefixDistinct a m ∧ ∀ i, i < m → a m ≠ a i := by
  constructor
  · intro h
    refine ⟨prefixDistinct_mono h (by omega), ?_⟩
    intro i hi heq
    have := h m (by omega) i (by omega) heq
    omega
  · rintro ⟨h, hn⟩ i hi j hj heq
    by_cases him : i = m
    · subst i
      by_cases hjm : j = m
      · exact hjm.symm
      · exact False.elim (hn j (by omega) heq)
    · by_cases hjm : j = m
      · subst j
        exact False.elim (hn i (by omega) heq.symm)
      · exact h i (by omega) j (by omega) heq

lemma poly_eval (a : ℕ → ℚ) (h : ℕ) (t : ℚ) :
    (poly a h).eval t = ∏ i ∈ range h, (t - a (i + 1)) / (a 0 - a (i + 1)) := by
  simp [poly, eval_prod, div_eq_mul_inv]

lemma poly_eval_reference {a : ℕ → ℚ} {h : ℕ}
    (ha : PrefixDistinct a (h + 1)) : (poly a h).eval (a 0) = 1 := by
  rw [poly_eval]
  apply prod_eq_one
  intro i hi
  apply div_self
  intro hz
  have heq := sub_eq_zero.mp hz
  have hi' := mem_range.mp hi
  have := ha 0 (by omega) (i+1) (by omega) heq
  omega

lemma poly_eval_previous {a : ℕ → ℚ} {h i : ℕ} (hi : i < h) :
    (poly a h).eval (a (i + 1)) = 0 := by
  rw [poly_eval]
  apply prod_eq_zero (mem_range.mpr hi)
  simp

lemma poly_eval_nonzero {a : ℕ → ℚ} {h : ℕ} {t : ℚ}
    (ha : PrefixDistinct a (h + 1))
    (ht : ∀ i, i < h + 1 → t ≠ a i) : (poly a h).eval t ≠ 0 := by
  rw [poly_eval, prod_ne_zero_iff]
  intro i hi
  have hi' := mem_range.mp hi
  refine div_ne_zero (sub_ne_zero.mpr (ht (i+1) (by omega))) ?_
  intro hz
  have := ha 0 (by omega) (i+1) (by omega) (sub_eq_zero.mp hz)
  omega

lemma residual_nonzero_iff (a : ℕ → ℚ) (h : ℕ) :
    residual a h ≠ 0 ↔ PrefixDistinct a (h + 1) := by
  induction h with
  | zero =>
      simp only [residual, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      intro i hi j hj heq
      omega
  | succ h ih =>
      rw [residual, mul_ne_zero_iff, ih]
      conv_rhs => rw [prefixDistinct_succ]
      constructor
      · rintro ⟨ha, he⟩
        refine ⟨ha, ?_⟩
        intro i hi heq
        apply he
        by_cases hi0 : i = 0
        · subst i
          rw [delta, ite_eq_left heq, heq, poly_eval_reference ha]
          ring
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
          rw [heq, poly_eval_previous (by omega : j < h)]
          have hneq : a (j+1) ≠ a 0 := by
            intro heq'
            have := ha (j+1) (by omega) 0 (by omega) heq'
            omega
          simp [delta, heq, hneq]
      · rintro ⟨ha, hn⟩
        refine ⟨ha, ?_⟩
        have hneq := hn 0 (by omega)
        rw [delta, ite_eq_right hneq, zero_sub, neg_ne_zero]
        exact poly_eval_nonzero ha hn

lemma poly_natDegree_le (a : ℕ → ℚ) (h : ℕ) : (poly a h).natDegree ≤ h := by
  unfold poly
  calc
    _ ≤ ∑ i ∈ range h,
        (((X - C (a (i+1))) * C ((a 0 - a (i+1))⁻¹)) : Polynomial ℚ).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ range h, 1 := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ (X - C (a (i+1)) : Polynomial ℚ).natDegree +
            (C ((a 0-a (i+1))⁻¹) : Polynomial ℚ).natDegree := natDegree_mul_le
        _ ≤ 1 := by simp
    _ = h := by simp

lemma poly_eval_coeff (a : ℕ → ℚ) (h : ℕ) (t : ℚ) :
    (poly a h).eval t = ∑ j ∈ range (h+1), (poly a h).coeff j * t^j := by
  exact eval_eq_sum_range' (by have := poly_natDegree_le a h; omega) t

/-- The untouched indicator factors after a given stage. -/
def tail (a : ℕ → ℚ) (start stop : ℕ) : ℚ :=
  ∏ i ∈ Ico start stop, delta a (i+1)

lemma tail_self (a : ℕ → ℚ) (m : ℕ) : tail a m m = 1 := by simp [tail]

lemma tail_succ (a : ℕ → ℚ) {start stop : ℕ} (h : start ≤ stop) :
    tail a start (stop+1) = tail a start stop * delta a (stop+1) := by
  exact prod_Ico_succ_top h _

/-- The exact algebraic telescoping identity underlying the interpolation. -/
lemma telescoping (a : ℕ → ℚ) (m : ℕ) :
    tail a 0 m =
      (∑ h ∈ range m, residual a h * (poly a h).eval (a (h+1)) * tail a (h+1) m)
        + residual a m := by
  induction m with
  | zero => simp [tail, residual]
  | succ m ih =>
      rw [tail_succ a (Nat.zero_le m), ih, sum_range_succ]
      have hs :
          (∑ h ∈ range m,
            residual a h * (poly a h).eval (a (h+1)) * tail a (h+1) (m+1)) =
          (∑ h ∈ range m,
            residual a h * (poly a h).eval (a (h+1)) * tail a (h+1) m) *
            delta a (m+1) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro h hh
        rw [tail_succ a (by have := mem_range.mp hh; omega)]
        ring
      rw [hs, tail_self, residual]
      ring

/-- Coefficient of a low-degree factor in the extracted term. -/
def coefficient (a : ℕ → ℚ) (m h j : ℕ) : ℚ :=
  residual a h * (poly a h).coeff j * tail a (h+1) m

/-- The local detector before restricting the alphabet. -/
def tester (a : ℕ → ℚ) (m : ℕ) : ℚ := tail a 0 m - residual a m

lemma tester_decomposition (a : ℕ → ℚ) (m : ℕ) :
    tester a m =
      ∑ h ∈ range m, ∑ j ∈ range (h+1), (a (h+1))^j * coefficient a m h j := by
  unfold tester
  rw [telescoping]
  simp only [add_sub_cancel_right]
  apply sum_congr rfl
  intro h hh
  rw [poly_eval_coeff, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  unfold coefficient
  ring

lemma poly_congr {a b : ℕ → ℚ} {h : ℕ}
    (hab : ∀ i, i ≤ h → a i = b i) : poly a h = poly b h := by
  unfold poly
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [hab 0 (by omega), hab (i+1) (by omega)]

lemma residual_congr {a b : ℕ → ℚ} {h : ℕ}
    (hab : ∀ i, i ≤ h → a i = b i) : residual a h = residual b h := by
  induction h with
  | zero => rfl
  | succ h ih =>
      rw [residual, residual, ih (by intro i hi; exact hab i (by omega)),
        poly_congr (by intro i hi; exact hab i (by omega))]
      simp only [delta, hab 0 (by omega), hab (h+1) (by omega)]

lemma coefficient_update (a : ℕ → ℚ) (m h j : ℕ) (t : ℚ) :
    coefficient (Function.update a (h+1) t) m h j = coefficient a m h j := by
  have hp : ∀ i, i ≤ h → Function.update a (h+1) t i = a i := by
    intro i hi
    apply Function.update_of_ne
    omega
  unfold coefficient
  rw [residual_congr hp, poly_congr hp]
  congr 1
  unfold tail
  apply prod_congr rfl
  intro i hi
  have hi' := mem_Ico.mp hi
  simp only [delta, Function.update_of_ne (by omega : i+1 ≠ h+1),
    Function.update_of_ne (by omega : 0 ≠ h+1)]

lemma tail_indicator (a : ℕ → ℚ) (m : ℕ) :
    tail a 0 m = if (∀ i, i < m+1 → a i = a 0) then 1 else 0 := by
  classical
  by_cases ha : ∀ i, i < m+1 → a i = a 0
  · rw [ite_eq_left ha]
    apply prod_eq_one
    intro i hi
    have hi' := mem_Ico.mp hi
    simp [delta, ha (i+1) (by omega)]
  · rw [ite_eq_right ha]
    push Not at ha
    obtain ⟨i, hi, hne⟩ := ha
    have hi0 : i ≠ 0 := by intro he; subst i; exact hne rfl
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    apply prod_eq_zero (show j ∈ Ico 0 m by simp; omega)
    simp [delta, hne]

lemma tester_mono (a : ℕ → ℚ) {m : ℕ} (hm : 1 ≤ m)
    (ha : ∀ i, i < m+1 → a i = a 0) : tester a m = 1 := by
  have hr : residual a m = 0 := by
    by_contra hne
    have hp := (residual_nonzero_iff a m).mp hne
    have := hp 1 (by omega) 0 (by omega) (ha 1 (by omega))
    omega
  rw [tester, tail_indicator, ite_eq_left ha, hr, sub_zero]

lemma tester_nonzero_iff (a : ℕ → ℚ) {m : ℕ} (hm : 1 ≤ m) :
    tester a m ≠ 0 ↔
      (∀ i, i < m+1 → a i = a 0) ∨ PrefixDistinct a (m+1) := by
  by_cases ha : ∀ i, i < m+1 → a i = a 0
  · rw [tester_mono a hm ha]
    exact iff_of_true one_ne_zero (Or.inl ha)
  · rw [tester, tail_indicator, ite_eq_right ha, zero_sub, neg_ne_zero,
      residual_nonzero_iff]
    simp only [ha, false_or]

/-- Extend a labelled finite tuple by zero, for the recursive construction. -/
def tupleSeq {α : Type*} {m : ℕ} (label : α → ℚ) (x : Fin (m+1) → α)
    (n : ℕ) : ℚ :=
  if hn : n < m+1 then label (x ⟨n, hn⟩) else 0

@[simp] lemma tupleSeq_at {α : Type*} {m : ℕ} (label : α → ℚ)
    (x : Fin (m+1) → α) (i : Fin (m+1)) :
    tupleSeq label x i.val = label (x i) := by simp only [tupleSeq, dite_eq_left i.isLt]

@[simp] lemma tupleSeq_zero {α : Type*} {m : ℕ} (label : α → ℚ)
    (x : Fin (m+1) → α) : tupleSeq label x 0 = label (x 0) := by simp [tupleSeq]

lemma tupleSeq_mono_iff {α : Type*} {m : ℕ} (label : α → ℚ)
    (hlabel : Function.Injective label) (x : Fin (m+1) → α) :
    (∀ i, i < m+1 → tupleSeq label x i = tupleSeq label x 0) ↔
      (∀ i, x i = x 0) := by
  constructor
  · intro h i
    apply hlabel
    simpa only [tupleSeq_at, tupleSeq_zero] using h i.val i.isLt
  · intro h i hi
    simp only [tupleSeq, dite_eq_left hi, Nat.zero_lt_succ, dite_true]
    exact congrArg label (h ⟨i, hi⟩)

lemma tupleSeq_distinct_iff {α : Type*} {m : ℕ} (label : α → ℚ)
    (hlabel : Function.Injective label) (x : Fin (m+1) → α) :
    PrefixDistinct (tupleSeq label x) (m+1) ↔ Function.Injective x := by
  constructor
  · intro h i j heq
    apply Fin.ext
    apply h i.val i.isLt j.val j.isLt
    simpa only [tupleSeq_at] using congrArg label heq
  · intro h i hi j hj heq
    have hval : label (x ⟨i, hi⟩) = label (x ⟨j, hj⟩) := by
      simpa only [tupleSeq, dite_eq_left hi, dite_eq_left hj] using heq
    exact congrArg Fin.val (h (hlabel hval))

lemma tupleSeq_update {α : Type*} {m : ℕ} (label : α → ℚ)
    (x : Fin (m+1) → α) (i : Fin (m+1)) (b : α) :
    tupleSeq label (Function.update x i b) =
      Function.update (tupleSeq label x) i.val (label b) := by
  classical
  funext n
  by_cases hn : n < m+1
  · by_cases hni : n = i.val
    · subst n
      simp
    · have hf : (⟨n, hn⟩ : Fin (m+1)) ≠ i := by
        intro he
        exact hni (congrArg Fin.val he)
      simp [tupleSeq, hn, Function.update_of_ne hni, Function.update_of_ne hf]
  · have hni : n ≠ i.val := by intro he; subst n; exact hn i.isLt
    simp [tupleSeq, hn, Function.update_of_ne hni]

end
end Interpolation

open Interpolation

/-- Lemma 6 of the manuscript, including the independence of every coefficient.

Here `m = k - 1`; the distinguished variable is coordinate zero.  The theorem is
valid for every injectively labelled alphabet, without assuming it is finite.
-/
theorem local_interpolation {α : Type*} (label : α → ℚ)
    (hlabel : Function.Injective label) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (q : (Fin (m+1) → α) → ℚ)
      (F : (i : Fin m) → Fin (i.val+1) → (Fin (m+1) → α) → ℚ),
      (∀ a, q (fun _ => a) = 1) ∧
      (∀ x, q x ≠ 0 ↔ (∀ i, x i = x 0) ∨ Function.Injective x) ∧
      (∀ x, q x = ∑ i : Fin m, ∑ j : Fin (i.val+1),
        (label (x i.succ))^j.val * F i j x) ∧
      (∀ i j x b, F i j (Function.update x i.succ b) = F i j x) := by
  classical
  let q : (Fin (m+1) → α) → ℚ := fun x => tester (tupleSeq label x) m
  let F : (i : Fin m) → Fin (i.val+1) → (Fin (m+1) → α) → ℚ :=
    fun i j x => coefficient (tupleSeq label x) m i.val j.val
  refine ⟨q, F, ?_, ?_, ?_, ?_⟩
  · intro a
    apply tester_mono _ (by omega)
    exact (tupleSeq_mono_iff label hlabel _).mpr (by intro i; rfl)
  · intro x
    change tester (tupleSeq label x) m ≠ 0 ↔ _
    rw [tester_nonzero_iff _ (by omega), tupleSeq_mono_iff label hlabel,
      tupleSeq_distinct_iff label hlabel]
  · intro x
    change tester (tupleSeq label x) m = _
    rw [tester_decomposition, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j hj
    change (tupleSeq label x i.succ.val)^j.val * _ = _
    rw [tupleSeq_at]
  · intro i j x b
    change coefficient (tupleSeq label (Function.update x i.succ b)) m i.val j.val = _
    rw [tupleSeq_update]
    exact coefficient_update _ _ _ _ _

end Sunflower
