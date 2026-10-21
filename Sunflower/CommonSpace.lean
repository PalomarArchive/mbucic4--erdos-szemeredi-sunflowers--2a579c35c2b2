module

public import Mathlib

/-!
# The common-space diagonal tensor lemma

This module proves Lemma 3 of the supplied sunflower manuscript over `ℚ`.
The anchor variable is separate from the remaining coordinates. A decomposition
uses the same finite family `p` of single-coordinate functions in every slot.
No linear independence assumption on `p` is needed.
-/

open scoped BigOperators

namespace Sunflower

public section

variable {U I J : Type*} [Fintype U] [Fintype I] [Fintype J]

/-- The homogeneous linear system whose rows are the common functions `p j`. -/
def annihilatorMap (p : J → U → ℚ) : (U → ℚ) →ₗ[ℚ] (J → ℚ) where
  toFun h j := ∑ u, h u * p j u
  map_add' h₁ h₂ := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c h := by
    ext j
    simp [Finset.mul_sum, mul_assoc]

/-- Contracting a slice against an annihilator of its one-coordinate factor
gives zero. Independence is expressed by invariance under coordinate updates. -/
theorem contract_slice_eq_zero [DecidableEq I]
    (a : U) (i : I) (h p : U → ℚ) (G : (I → U) → ℚ)
    (horth : ∑ u, h u * p u = 0)
    (hindep : ∀ x b, G (Function.update x i b) = G x) :
    (∑ x : I → U, p (x i) * G x * ∏ t, h (x t)) = 0 := by
  classical
  let e := Equiv.funSplitAt i U
  have hsplit (b : U) (y : {t : I // t ≠ i} → U) :
      e.symm (b, y) = Function.update (e.symm (a, y)) i b := by
    funext t
    by_cases ht : t = i
    · subst t
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, ht]
  have hprod (x : I → U) (b : U) :
      (∏ t, h (Function.update x i b t)) =
        h b * ∏ t ∈ Finset.univ.erase i, h (x t) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun t => h (Function.update x i b t)) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro t ht
    simp [(Finset.mem_erase.mp ht).1]
  rw [← e.symm.sum_comp (fun x => p (x i) * G x * ∏ t, h (x t)),
    Fintype.sum_prod_type_right]
  apply Finset.sum_eq_zero
  intro y _
  calc
    (∑ b, p (e.symm (b, y) i) * G (e.symm (b, y)) *
        ∏ t, h (e.symm (b, y) t)) =
        ∑ b, (h b * p b) *
          (G (e.symm (a, y)) *
            ∏ t ∈ Finset.univ.erase i, h (e.symm (a, y) t)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hsplit b y, Function.update_self, hindep, hprod]
      ring
    _ = 0 := by rw [← Finset.sum_mul, horth, zero_mul]

/-- A diagonal tensor with a common-space slice decomposition has no nonzero
annihilator of the common one-coordinate functions. This is the contraction
step in Lemma 3 and does not use dimension theory. -/
theorem annihilator_eq_zero_of_diagonal [DecidableEq I]
    (f : U → (I → U) → ℚ) (p : J → U → ℚ)
    (G : I → J → U → (I → U) → ℚ)
    (hdiag : ∀ a x, f a x ≠ 0 ↔ ∀ i, x i = a)
    (hdecomp : ∀ a x, f a x = ∑ i, ∑ j, p j (x i) * G i j a x)
    (hindep : ∀ i j a x b, G i j a (Function.update x i b) = G i j a x)
    (h : U → ℚ) (horth : ∀ j, ∑ u, h u * p j u = 0) : h = 0 := by
  classical
  funext a
  change h a = 0
  by_contra ha
  have hzero : (∑ x : I → U, f a x * ∏ i, h (x i)) = 0 := by
    simp_rw [hdecomp, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    exact contract_slice_eq_zero a i h (p j) (G i j a) (horth j) (hindep i j a)
  have hsingle : (∑ x : I → U, f a x * ∏ i, h (x i)) =
      f a (fun _ => a) * ∏ _i : I, h a := by
    apply Finset.sum_eq_single (fun _ => a)
    · intro x _ hxa
      have hfx : f a x = 0 := by
        by_contra hfx
        exact hxa (funext ((hdiag a x).mp hfx))
      simp [hfx]
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  have hnonzero : f a (fun _ => a) * (∏ _i : I, h a) ≠ 0 := by
    apply mul_ne_zero
    · exact (hdiag a (fun _ => a)).mpr (fun _ => rfl)
    · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => ha)
  exact hnonzero (hsingle.symm.trans hzero)

/-- The linear system associated to a common-space diagonal decomposition
is injective. Its rank therefore bounds the number of diagonal entries. -/
theorem annihilatorMap_injective_of_diagonal [DecidableEq I]
    (f : U → (I → U) → ℚ) (p : J → U → ℚ)
    (G : I → J → U → (I → U) → ℚ)
    (hdiag : ∀ a x, f a x ≠ 0 ↔ ∀ i, x i = a)
    (hdecomp : ∀ a x, f a x = ∑ i, ∑ j, p j (x i) * G i j a x)
    (hindep : ∀ i j a x b, G i j a (Function.update x i b) = G i j a x) :
    Function.Injective (annihilatorMap p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro h hh
  apply annihilator_eq_zero_of_diagonal f p G hdiag hdecomp hindep h
  intro j
  exact congrFun hh j

/-- **Common-space diagonal lemma** (Lemma 3 of the manuscript).
If an anchored diagonal tensor has slice factors from one common family of
`card J` functions, its number of diagonal entries is at most `card J`.
In particular one can take `J` to index a basis of the common function space. -/
theorem common_space_card_le [DecidableEq I]
    (f : U → (I → U) → ℚ) (p : J → U → ℚ)
    (G : I → J → U → (I → U) → ℚ)
    (hdiag : ∀ a x, f a x ≠ 0 ↔ ∀ i, x i = a)
    (hdecomp : ∀ a x, f a x = ∑ i, ∑ j, p j (x i) * G i j a x)
    (hindep : ∀ i j a x b, G i j a (Function.update x i b) = G i j a x) :
    Fintype.card U ≤ Fintype.card J := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (annihilatorMap_injective_of_diagonal f p G hdiag hdecomp hindep)
  simpa only [Module.finrank_pi] using h

/-- A finite-term version of the common-space diagonal lemma. Every term may
choose its own slice slot and its own member of the common function family. -/
theorem common_space_card_le_terms [DecidableEq I]
    {T : Type*} [Fintype T]
    (f : U → (I → U) → ℚ) (p : J → U → ℚ)
    (slot : T → I) (index : T → J) (G : T → U → (I → U) → ℚ)
    (hdiag : ∀ a x, f a x ≠ 0 ↔ ∀ i, x i = a)
    (hdecomp : ∀ a x, f a x = ∑ t, p (index t) (x (slot t)) * G t a x)
    (hindep : ∀ t a x b,
      G t a (Function.update x (slot t) b) = G t a x) :
    Fintype.card U ≤ Fintype.card J := by
  classical
  have hinj : Function.Injective (annihilatorMap p) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro h hh
    have horth (j : J) : ∑ u, h u * p j u = 0 := congrFun hh j
    funext a
    change h a = 0
    by_contra ha
    have hzero : (∑ x : I → U, f a x * ∏ i, h (x i)) = 0 := by
      simp_rw [hdecomp, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      exact contract_slice_eq_zero a (slot t) h (p (index t))
        (G t a) (horth (index t)) (hindep t a)
    have hsingle : (∑ x : I → U, f a x * ∏ i, h (x i)) =
        f a (fun _ => a) * ∏ _i : I, h a := by
      apply Finset.sum_eq_single (fun _ => a)
      · intro x _ hxa
        have hfx : f a x = 0 := by
          by_contra hfx
          exact hxa (funext ((hdiag a x).mp hfx))
        simp [hfx]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    have hnonzero : f a (fun _ => a) * (∏ _i : I, h a) ≠ 0 := by
      apply mul_ne_zero
      · exact (hdiag a (fun _ => a)).mpr (fun _ => rfl)
      · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => ha)
    exact hnonzero (hsingle.symm.trans hzero)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi] using h

end

end Sunflower
