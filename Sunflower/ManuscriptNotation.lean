module

public import Sunflower.Estimates

@[expose] public section

namespace Sunflower

/-- The real-valued base used by the formalization is exactly the manuscript's
`(2k)^(2/(k-1)) D^(1-1/(k-1))`. -/
theorem vectorBase_eq_manuscript (k D : ℕ) :
    vectorBase k D = (2 * (k : ℝ)) ^ (2 / ((k : ℝ) - 1)) *
      (D : ℝ) ^ (1 - 1 / ((k : ℝ) - 1)) := by
  unfold vectorBase
  congr 1
  calc
    (4 * (k : ℝ)^2) ^ (1 / ((k : ℝ)-1)) =
        ((2 * (k : ℝ))^2) ^ (1 / ((k : ℝ)-1)) := by congr 1; ring
    _ = (2 * (k : ℝ)) ^ (2 * (1 / ((k : ℝ)-1))) :=
      (Real.rpow_natCast_mul (by positivity) 2 _).symm
    _ = (2 * (k : ℝ)) ^ (2 / ((k : ℝ)-1)) := by congr 1; ring

end Sunflower
