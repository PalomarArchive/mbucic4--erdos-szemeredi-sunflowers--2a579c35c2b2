module

public import Sunflower.Basic
public import Sunflower.ExpansionDefs
public import Sunflower.CommonSpace
public import Sunflower.Counting

/-!
# Tensoring the local interpolation construction

Each local monomial has a low exponent in one of the last `m` variables.
After multiplying in `n` coordinates, one of those variables has at least
`n/m` low coordinates. This is the combinatorial step in Lemma 7.
-/

@[expose] public section

open scoped BigOperators

namespace Sunflower

/-- The product of a local tester over all coordinates. -/
def tensor {m n D : ℕ} (q : (Fin (m + 1) → Fin D) → ℚ)
    (x : Fin (m + 1) → Fin n → Fin D) : ℚ :=
  ∏ r, q (fun i => x i r)

/-- Products of nonzero local testers test the vector sunflower relation. -/
theorem tensor_ne_zero_iff {m n D : ℕ}
    (q : (Fin (m + 1) → Fin D) → ℚ)
    (hq : ∀ a, q a ≠ 0 ↔ (∀ i, a i = a 0) ∨ Function.Injective a)
    (x : Fin (m + 1) → Fin n → Fin D) :
    tensor q x ≠ 0 ↔ VectorPattern x := by
  classical
  simp only [tensor, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h r
    rcases (hq _).mp (h r) with hmono | hinj
    · exact Or.inl (fun i j => (hmono i).trans (hmono j).symm)
    · exact Or.inr hinj
  · intro h r
    apply (hq _).mpr
    rcases h r with hmono | hinj
    · exact Or.inl (fun i => hmono i 0)
    · exact Or.inr hinj

/-- A polynomial row evaluates one ordinary monomial on one vector. -/
def monomial {n D : ℕ} (d : Fin n → Fin D) (x : Fin n → Fin D) : ℚ :=
  ∏ r, ((x r).val : ℚ) ^ (d r).val

/-- Some row of every product term belongs to the common exponent family. -/
theorem exists_good_row {m n D : ℕ} (hm : 0 < m)
    {q : (Fin (m + 1) → Fin D) → ℚ} (E : LowExpansion m D q)
    (t : Fin n → E.Term) :
    ∃ i : Fin m, (fun r => E.exponent (t r) i.succ) ∈ goodExponents (m + 1) n D := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let S : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun r => (E.exponent (t r) i.succ).val < m)
  have hcover : Finset.univ.biUnion S = (Finset.univ : Finset (Fin n)) := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨i, hi⟩ := E.low (t r)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hi⟩⟩
  have hsum : n ≤ ∑ i, (S i).card := by
    simpa only [hcover, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_biUnion_le (s := Finset.univ) (t := S))
  have hmul : (∑ _i : Fin m, n) ≤ ∑ i, m * (S i).card := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum] using Nat.mul_le_mul_left m hsum
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hmul
  exact ⟨i, by simpa [goodExponents, S] using hi⟩

/-- The finite product expands into a finite sum of global monomials. -/
theorem tensor_expand {m n D : ℕ}
    {q : (Fin (m + 1) → Fin D) → ℚ} (E : LowExpansion m D q)
    (x : Fin (m + 1) → Fin n → Fin D) :
    tensor q x = ∑ t : Fin n → E.Term,
      (∏ r, E.coefficient (t r)) *
        ∏ i, monomial (fun r => E.exponent (t r) i) (x i) := by
  classical
  simp only [tensor, E.expand]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

/-- The tensor obtained from a local low-exponent expansion bounds every
vector-sunflower-free family by the number of good exponent vectors. -/
theorem card_le_goodExponents_of_expansion {m n D : ℕ} (hm : 0 < m)
    (q : (Fin (m + 1) → Fin D) → ℚ)
    (hq : ∀ a, q a ≠ 0 ↔ (∀ i, a i = a 0) ∨ Function.Injective a)
    (E : LowExpansion m D q) (V : Finset (Fin n → Fin D))
    (hV : VectorSunflowerFree (m + 1) V) :
    V.card ≤ (goodExponents (m + 1) n D).card := by
  classical
  let T := Fin n → E.Term
  let slot : T → Fin m := fun t => Classical.choose (exists_good_row hm E t)
  let index : T → goodExponents (m + 1) n D := fun t =>
    ⟨fun r => E.exponent (t r) (slot t).succ,
      Classical.choose_spec (exists_good_row hm E t)⟩
  let p : goodExponents (m + 1) n D → V → ℚ :=
    fun d a => monomial d.val a.val
  let f : V → (Fin m → V) → ℚ := fun a x =>
    tensor q (fun i => (Fin.cons (α := fun _ => V) a x i).val)
  let G : T → V → (Fin m → V) → ℚ := fun t a x =>
    (∏ r, E.coefficient (t r)) *
      monomial (fun r => E.exponent (t r) 0) a.val *
      ∏ i ∈ Finset.univ.erase (slot t),
        monomial (fun r => E.exponent (t r) i.succ) (x i).val
  have hdiag : ∀ a x, f a x ≠ 0 ↔ ∀ i, x i = a := by
    intro a x
    change tensor q (fun i => (Fin.cons (α := fun _ => V) a x i).val) ≠ 0 ↔ _
    rw [tensor_ne_zero_iff q hq,
      vectorPattern_iff_monochromatic hV (fun i => (Fin.cons (α := fun _ => V) a x i).property)]
    constructor
    · intro h i
      exact Subtype.ext (h i.succ 0)
    · intro h
      have heq : Fin.cons (α := fun _ => V) a x = fun _ => a := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · exact h j
      intro i j
      simp only [heq]
  have hdecomp : ∀ a x, f a x = ∑ t, p (index t) (x (slot t)) * G t a x := by
    intro a x
    change tensor q (fun i => (Fin.cons (α := fun _ => V) a x i).val) = _
    rw [tensor_expand E]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin m => monomial (fun r => E.exponent (t r) i.succ) (x i).val)
      (Finset.mem_univ (slot t))]
    change _ = monomial (fun r => E.exponent (t r) (slot t).succ) (x (slot t)).val *
      ((∏ r, E.coefficient (t r)) *
        monomial (fun r => E.exponent (t r) 0) a.val *
        ∏ i ∈ Finset.univ.erase (slot t),
          monomial (fun r => E.exponent (t r) i.succ) (x i).val)
    ring
  have hindep : ∀ t a x b, G t a (Function.update x (slot t) b) = G t a x := by
    intro t a x b
    dsimp [G]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have h := common_space_card_le_terms f p slot index G hdiag hdecomp hindep
  simpa only [Fintype.card_coe] using h

end Sunflower
