module

public import Sunflower.Interpolation
public import Sunflower.ExpansionDefs

@[expose] public section

open scoped BigOperators
open Finset Polynomial

namespace Sunflower
namespace Grid

noncomputable section

/-- The natural embedding of a finite alphabet into the rationals. -/
def label {D : ℕ} (b : Fin D) : ℚ := b.val

lemma label_injective {D : ℕ} : Function.Injective (@label D) := by
  intro a b h
  apply Fin.ext
  unfold label at h
  exact_mod_cast h

/-- The univariate Lagrange basis at one alphabet symbol. -/
def basis {D : ℕ} (b : Fin D) : Polynomial ℚ :=
  Lagrange.basis univ label b

lemma basis_eval {D : ℕ} (b a : Fin D) :
    (basis b).eval (label a) = if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst a
    rw [ite_eq_left rfl]
    exact Lagrange.eval_basis_self (fun _ _ _ _ h => label_injective h) (mem_univ _)
  · rw [ite_eq_right hab]
    exact Lagrange.eval_basis_of_ne (Ne.symm hab) (mem_univ a)

lemma basis_degree {D : ℕ} (b : Fin D) : (basis b).natDegree = D-1 := by
  simpa [basis] using
    Lagrange.natDegree_basis (s := (univ : Finset (Fin D))) (v := label)
      (fun _ _ _ _ h => label_injective h) (mem_univ b)

lemma basis_expansion {D : ℕ} (b a : Fin D) :
    (if a = b then (1 : ℚ) else 0) =
      ∑ d : Fin D, (basis b).coeff d.val * (label a)^d.val := by
  rw [← basis_eval]
  rw [eval_eq_sum_range' (n := D) (by rw [basis_degree]; have := b.isLt; omega)]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

lemma grid_delta {J : Type*} [Fintype J] [DecidableEq J] (a b : J → Fin D) :
    (∏ r, if a r = b r then (1 : ℚ) else 0) = if a = b then 1 else 0 := by
  classical
  by_cases hab : a = b
  · subst b
    simp
  · rw [ite_eq_right hab]
    have hex : ∃ r, a r ≠ b r := by
      by_contra hn
      push Not at hn
      exact hab (funext hn)
    obtain ⟨r, hr⟩ := hex
    apply prod_eq_zero (mem_univ r)
    simp [hr]

/-- Coefficients of a polynomial representative on a finite Cartesian grid. -/
def coefficients {J : Type*} [Fintype J] [DecidableEq J] (g : (J → Fin D) → ℚ)
    (e : J → Fin D) : ℚ :=
  ∑ b : J → Fin D, g b * ∏ r, (basis (b r)).coeff (e r).val

/-- Every rational-valued function on a finite grid has degree below `D` in each
variable. The proof expands the tensor product of univariate Lagrange bases. -/
lemma expansion {J : Type*} [Fintype J] [DecidableEq J] (g : (J → Fin D) → ℚ) (a : J → Fin D) :
    g a = ∑ e : J → Fin D, coefficients g e * ∏ r, (label (a r))^(e r).val := by
  classical
  calc
    g a = ∑ b : J → Fin D, g b * ∏ r, if a r = b r then (1 : ℚ) else 0 := by
      simp only [grid_delta]
      simp
    _ = ∑ b : J → Fin D, g b *
        ∏ r, ∑ d : Fin D, (basis (b r)).coeff d.val * (label (a r))^d.val := by
      simp_rw [basis_expansion]
    _ = ∑ b : J → Fin D, ∑ e : J → Fin D,
        g b * ((∏ r, (basis (b r)).coeff (e r).val) *
          ∏ r, (label (a r))^(e r).val) := by
      simp_rw [Fintype.prod_sum, mul_sum, prod_mul_distrib]
    _ = ∑ e : J → Fin D, coefficients g e * ∏ r, (label (a r))^(e r).val := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      simp only [coefficients, sum_mul, mul_assoc]

end
end Grid

/-- Turn the low-power decomposition into a finite, coordinatewise bounded
monomial expansion, as in the first paragraph of Lemma 7. -/
noncomputable def lowExpansionOfLocal {m D : ℕ} (hm : 2 ≤ m) (hD : m ≤ D)
    (q : (Fin (m+1) → Fin D) → ℚ)
    (F : (i : Fin m) → Fin (i.val+1) → (Fin (m+1) → Fin D) → ℚ)
    (hq : ∀ a, q a = ∑ i : Fin m, ∑ j : Fin (i.val+1),
      (Grid.label (a i.succ))^j.val * F i j a)
    (hF : ∀ i j a b, F i j (Function.update a i.succ b) = F i j a) :
    LowExpansion m D q := by
  classical
  let zeroD : Fin D := ⟨0, by omega⟩
  let g : (i : Fin m) → Fin (i.val+1) → (Fin m → Fin D) → ℚ :=
    fun i j b => F i j (i.succ.insertNth zeroD b)
  let ex : (Σ i : Fin m, Fin (i.val+1) × (Fin m → Fin D)) → Fin (m+1) → Fin D :=
    fun t => t.1.succ.insertNth ⟨t.2.1.val, by have := t.2.1.isLt; have := t.1.isLt; omega⟩ t.2.2
  refine { Term := Σ i : Fin m, Fin (i.val+1) × (Fin m → Fin D)
           coefficient := fun t => Grid.coefficients (g t.1 t.2.1) t.2.2
           exponent := ex
           low := ?_
           expand := ?_ }
  · intro t
    refine ⟨t.1, ?_⟩
    simp only [ex, Fin.insertNth_apply_same]
    have := t.2.1.isLt
    have := t.1.isLt
    omega
  · intro a
    rw [hq]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hg : g i j (i.succ.removeNth a) = F i j a := by
      change F i j (i.succ.insertNth zeroD (i.succ.removeNth a)) = F i j a
      rw [Fin.insertNth_removeNth, hF]
    rw [← hg, Grid.expansion (g i j) (i.succ.removeNth a), mul_sum]
    apply sum_congr rfl
    intro e he
    rw [Fin.prod_univ_succAbove _ i.succ]
    simp only [ex, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      Fin.removeNth, Grid.label]
    ring

/-- Existence of a local sunflower detector with a bounded monomial expansion. -/
theorem exists_lowExpansion {m D : ℕ} (hm : 2 ≤ m) (hD : m ≤ D) :
    ∃ q : (Fin (m+1) → Fin D) → ℚ,
      (∀ a, q (fun _ => a) = 1) ∧
      (∀ x, q x ≠ 0 ↔ (∀ i, x i = x 0) ∨ Function.Injective x) ∧
      Nonempty (LowExpansion m D q) := by
  obtain ⟨q, F, hdiag, hsupp, hdec, hind⟩ :=
    local_interpolation Grid.label Grid.label_injective hm
  exact ⟨q, hdiag, hsupp, ⟨lowExpansionOfLocal hm hD q F hdec hind⟩⟩

end Sunflower
