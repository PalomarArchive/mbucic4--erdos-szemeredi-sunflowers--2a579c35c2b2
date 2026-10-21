module

public import Sunflower.Main

/-! # Proved declarations corresponding to `Challenge.lean` -/

public section

namespace ErdosSzemeredi

/-- Theorem 2 of the supplied manuscript. -/
theorem vector_bound (k n D : ℕ) (hk : 3 ≤ k) (hD : 1 ≤ D)
    (V : Finset (Fin n → Fin D)) (hV : Sunflower.VectorSunflowerFree k V) :
    (V.card : ℝ) ≤ Sunflower.vectorBase k D ^ n := by
  exact Sunflower.vector_bound k n D hk hD V hV

/-- Theorem 1 of the supplied manuscript. -/
theorem set_bound (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N)
    (F : Finset (Finset (Fin N))) (hF : Sunflower.SetSunflowerFree k F) :
    (F.card : ℝ) ≤ 3 * (2 - 1 / (16 * (k : ℝ) ^ 3)) ^ N := by
  exact Sunflower.set_bound k N hk hN F hF

/-- The Erdős–Szemerédi sunflower conjecture, with no prefactor. -/
theorem sunflower_conjecture (k : ℕ) (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c < 2 ∧
      ∀ N : ℕ, k - 1 ≤ N → ∀ F : Finset (Finset (Fin N)),
        Sunflower.SetSunflowerFree k F → (F.card : ℝ) ≤ c ^ N := by
  exact Sunflower.sunflower_conjecture k hk

end ErdosSzemeredi
