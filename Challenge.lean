module

public import Mathlib

/-!
# Erdős–Szemerédi sunflower bounds: statement of record

Source: Matija Bucić, Fankang He, and Hyunwoo Lee,
*Proof of the Erdős-Szemerédi sunflower conjecture*, supplied manuscript,
20 October 2026.  This module deliberately contains statement holes.
`Solution.lean` proves the same declarations without importing this module.

The alphabet is `Fin D` and the ground set is `Fin N`, equivalent to the
manuscript's `[D]` and `[N]`.  Injectivity requires distinct sunflower members.
The vector base `(4 k²)^(1/(k-1))` equals the manuscript's `(2k)^(2/(k-1))`.
-/

@[expose] public section

namespace Sunflower

/-- All entries of a tuple agree. -/
def Monochromatic {ι α : Type*} (x : ι → α) : Prop :=
  ∀ i j, x i = x j

/-- Each coordinate is constant or has pairwise distinct entries. -/
def VectorPattern {k n D : ℕ} (x : Fin k → Fin n → Fin D) : Prop :=
  ∀ r, Monochromatic (fun i => x i r) ∨ Function.Injective (fun i => x i r)

/-- There are no `k` distinct members with the vector sunflower pattern. -/
def VectorSunflowerFree (k : ℕ) {n D : ℕ} (V : Finset (Fin n → Fin D)) : Prop :=
  ∀ x : Fin k → Fin n → Fin D,
    (∀ i, x i ∈ V) → Function.Injective x → ¬ VectorPattern x

/-- Every intersection of two distinct members is the same core. -/
def SetPattern {k : ℕ} {α : Type*} [DecidableEq α] (x : Fin k → Finset α) : Prop :=
  ∃ core : Finset α, ∀ i j, i ≠ j → x i ∩ x j = core

/-- There are no `k` distinct sets forming a sunflower. -/
def SetSunflowerFree (k : ℕ) {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) : Prop :=
  ∀ x : Fin k → Finset α, (∀ i, x i ∈ F) → Function.Injective x → ¬ SetPattern x

/-- The constant in Theorem 2. -/
noncomputable def vectorBase (k D : ℕ) : ℝ :=
  Real.rpow (4 * (k : ℝ) ^ 2) (1 / ((k : ℝ) - 1)) *
    Real.rpow (D : ℝ) (1 - 1 / ((k : ℝ) - 1))

end Sunflower

namespace ErdosSzemeredi

/-- Theorem 2: a power saving in the alphabet size, for every fixed `k ≥ 3`.
The formal statement also includes the harmless zero-coordinate case. -/
theorem vector_bound (k n D : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : Sunflower.VectorSunflowerFree k V) :
    (V.card : ℝ) ≤ Sunflower.vectorBase k D ^ n := by
  sorry

/-- Theorem 1: an explicit exponential improvement over the Boolean cube. -/
theorem set_bound (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N)
    (F : Finset (Finset (Fin N))) (hF : Sunflower.SetSunflowerFree k F) :
    (F.card : ℝ) ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ N := by
  sorry

/-- The usual conjecture: one base below two works for every admissible
ground-set size.  The threshold `N ≥ k - 1` is essential. -/
theorem sunflower_conjecture (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧
      ∀ N : ℕ, k - 1 ≤ N → ∀ F : Finset (Finset (Fin N)),
        Sunflower.SetSunflowerFree k F → (F.card : ℝ) ≤ c ^ N := by
  sorry

end ErdosSzemeredi
