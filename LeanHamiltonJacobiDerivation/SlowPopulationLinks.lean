import LeanHamiltonJacobiDerivation.OccupiedSlowFamily

/-!
# Neighbor control for action-balanced matter occupation

The fifth-power χ restoring response is evaluated on the proved χ band.
Its local variation must be bounded before the occupied matter clock can be
treated as slowly varying.
-/

namespace LeanHamiltonJacobi

noncomputable section

/-- Elementary fifth-power link estimate on the range of the exact χ
restoring displacement `361 - f²`. -/
theorem fifth_power_link_bound (x y : ℝ)
    (hx0 : 0 ≤ x) (hx37 : x ≤ 37)
    (hy0 : 0 ≤ y) (hy37 : y ≤ 37) :
    |x ^ 5 - y ^ 5| ≤ 5 * 37 ^ 4 * |x - y| := by
  have hfactor : x ^ 5 - y ^ 5 =
      (x - y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
        x * y ^ 3 + y ^ 4) := by ring
  have hnonneg : 0 ≤ x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
      x * y ^ 3 + y ^ 4 := by positivity
  have hx4 : x ^ 4 ≤ 37 ^ 4 := pow_le_pow_left₀ hx0 hx37 4
  have hy4 : y ^ 4 ≤ 37 ^ 4 := pow_le_pow_left₀ hy0 hy37 4
  have hx3y : x ^ 3 * y ≤ 37 ^ 4 := by
    calc
      _ ≤ 37 ^ 3 * y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx37 3) hy0
      _ ≤ 37 ^ 3 * 37 := mul_le_mul_of_nonneg_left hy37 (by positivity)
      _ = 37 ^ 4 := by ring
  have hx2y2 : x ^ 2 * y ^ 2 ≤ 37 ^ 4 := by
    calc
      _ ≤ 37 ^ 2 * y ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx37 2)
          (by positivity)
      _ ≤ 37 ^ 2 * 37 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy37 2)
          (by positivity)
      _ = 37 ^ 4 := by ring
  have hxy3 : x * y ^ 3 ≤ 37 ^ 4 := by
    calc
      _ ≤ 37 * y ^ 3 := mul_le_mul_of_nonneg_right hx37 (by positivity)
      _ ≤ 37 * 37 ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy37 3)
          (by positivity)
      _ = 37 ^ 4 := by ring
  have hsum : x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
      x * y ^ 3 + y ^ 4 ≤ 5 * 37 ^ 4 := by
    nlinarith
  rw [hfactor, abs_mul, abs_of_nonneg hnonneg]
  calc
    |x - y| * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
      x * y ^ 3 + y ^ 4) ≤
        |x - y| * (5 * 37 ^ 4) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 5 * 37 ^ 4 * |x - y| := by ring

end
end LeanHamiltonJacobi
