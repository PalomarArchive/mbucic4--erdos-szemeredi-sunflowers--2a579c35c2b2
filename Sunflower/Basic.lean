module

public import Mathlib

/-!
# Sunflowers of sets and vectors

Definitions matching the attached manuscript of Bucić, He, and Lee.
Tuples are indexed by `Fin k`; a sunflower consists of distinct objects.
-/

@[expose] public section

namespace Sunflower

/-- Every entry of a tuple is equal to every other entry. -/
def Monochromatic {ι α : Type*} (x : ι → α) : Prop :=
  ∀ i j, x i = x j

/-- The coordinate condition in the vector sunflower problem. -/
def VectorPattern {k n D : ℕ} (x : Fin k → Fin n → Fin D) : Prop :=
  ∀ r, Monochromatic (fun i => x i r) ∨ Function.Injective (fun i => x i r)

/-- A family has no `k` distinct vectors forming a vector sunflower. -/
def VectorSunflowerFree (k : ℕ) {n D : ℕ} (V : Finset (Fin n → Fin D)) : Prop :=
  ∀ x : Fin k → Fin n → Fin D,
    (∀ i, x i ∈ V) → Function.Injective x → ¬ VectorPattern x

/-- Every intersection of two distinct members is one fixed core. -/
def SetPattern {k : ℕ} {α : Type*} [DecidableEq α] (x : Fin k → Finset α) : Prop :=
  ∃ core : Finset α, ∀ i j, i ≠ j → x i ∩ x j = core

/-- A family has no sunflower of `k` distinct sets. -/
def SetSunflowerFree (k : ℕ) {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) : Prop :=
  ∀ x : Fin k → Finset α, (∀ i, x i ∈ F) → Function.Injective x → ¬ SetPattern x

/-- A repeated vector in an allowed coordinate pattern forces all vectors to agree. -/
theorem vectorPattern_eq_of_repeat {k n D : ℕ}
    {x : Fin k → Fin n → Fin D} (h : VectorPattern x)
    {i j : Fin k} (hij : i ≠ j) (heq : x i = x j) : Monochromatic x := by
  intro a b
  funext r
  rcases h r with hm | hr
  · exact hm a b
  · exact False.elim (hij (hr (congrFun heq r)))

/-- On a sunflower-free family, the only allowed tuples are constant. -/
theorem vectorPattern_iff_monochromatic {k n D : ℕ}
    {V : Finset (Fin n → Fin D)} (hV : VectorSunflowerFree k V)
    {x : Fin k → Fin n → Fin D} (hx : ∀ i, x i ∈ V) :
    VectorPattern x ↔ Monochromatic x := by
  constructor
  · intro h
    by_contra hn
    have hi : Function.Injective x := by
      intro i j heq
      by_contra hij
      exact hn (vectorPattern_eq_of_repeat h hij heq)
    exact hV x hx hi h
  · intro h r
    exact Or.inl (fun i j => congrFun (h i j) r)

/-- Trivial alphabet bound, also valid for empty alphabets and zero coordinates. -/
theorem card_vector_family_le {n D : ℕ} (V : Finset (Fin n → Fin D)) :
    V.card ≤ D ^ n := by
  simpa using Finset.card_le_univ V

/-- Trivial Boolean cube bound. -/
theorem card_set_family_le {N : ℕ} (F : Finset (Finset (Fin N))) :
    F.card ≤ 2 ^ N := by
  simpa using Finset.card_le_univ F

end Sunflower
