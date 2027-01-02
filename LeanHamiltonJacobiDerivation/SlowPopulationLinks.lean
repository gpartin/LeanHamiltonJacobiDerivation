import LeanHamiltonJacobiDerivation.OccupiedSlowFamily

/-!
# Neighbor control for action-balanced matter occupation

The fifth-power χ restoring response is evaluated on the proved χ band.
Its local variation must be bounded before the occupied matter clock can be
treated as slowly varying.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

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

/-- The fifth-power argument at adjacent sites changes at most at the native
inverse profile scale. -/
theorem slow_cosine_displacement_link (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |(361 - slowCosineProfile R i ^ 2) -
      (361 - slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2)| ≤
        19 / (2 * R) := by
  let j := infiniteGeometry.neighbor i d
  obtain ⟨hilo, hihi⟩ := slow_cosine_band R i
  obtain ⟨hjlo, hjhi⟩ := slow_cosine_band R j
  have hsum : 0 ≤ slowCosineProfile R j + slowCosineProfile R i := by
    linarith
  have hsumhi : slowCosineProfile R j + slowCosineProfile R i ≤ 38 := by
    linarith
  have heq : (361 - slowCosineProfile R i ^ 2) -
      (361 - slowCosineProfile R j ^ 2) =
      (slowCosineProfile R j - slowCosineProfile R i) *
        (slowCosineProfile R j + slowCosineProfile R i) := by ring
  rw [heq, abs_mul, abs_of_nonneg hsum]
  calc
    |slowCosineProfile R j - slowCosineProfile R i| *
        (slowCosineProfile R j + slowCosineProfile R i) ≤
      |slowCosineProfile R i - slowCosineProfile R j| * 38 := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hsumhi (abs_nonneg _)
    _ ≤ (1 / (4 * R)) * 38 :=
      mul_le_mul_of_nonneg_right
        (slow_cosine_neighbor_bound R hR i d) (by norm_num)
    _ = 19 / (2 * R) := by ring

/-- The actual fifth-power restoring contribution varies slowly across an
edge of the action-balanced occupied family, without freezing its value. -/
theorem slow_cosine_well_link (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |3 * (361 - slowCosineProfile R i ^ 2) ^ 5 / 19 ^ 8 -
      3 * (361 - slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2) ^ 5 /
        19 ^ 8| ≤ 1 / R := by
  let j := infiniteGeometry.neighbor i d
  obtain ⟨hilo, hihi⟩ := slow_cosine_band R i
  obtain ⟨hjlo, hjhi⟩ := slow_cosine_band R j
  have hix0 : 0 ≤ 361 - slowCosineProfile R i ^ 2 := by nlinarith
  have hix37 : 361 - slowCosineProfile R i ^ 2 ≤ 37 := by nlinarith
  have hjx0 : 0 ≤ 361 - slowCosineProfile R j ^ 2 := by nlinarith
  have hjx37 : 361 - slowCosineProfile R j ^ 2 ≤ 37 := by nlinarith
  have hp := fifth_power_link_bound
    (361 - slowCosineProfile R i ^ 2)
    (361 - slowCosineProfile R j ^ 2)
    hix0 hix37 hjx0 hjx37
  have hd := slow_cosine_displacement_link R hR i d
  have hRpos : 0 < R := by linarith
  have hc : 3 / (19 : ℝ) ^ 8 * (5 * 37 ^ 4) * (19 / 2) ≤ 1 := by
    norm_num
  have heq : 3 * (361 - slowCosineProfile R i ^ 2) ^ 5 / 19 ^ 8 -
      3 * (361 - slowCosineProfile R j ^ 2) ^ 5 / 19 ^ 8 =
      (3 / (19 : ℝ) ^ 8) *
        ((361 - slowCosineProfile R i ^ 2) ^ 5 -
          (361 - slowCosineProfile R j ^ 2) ^ 5) := by ring
  rw [heq, abs_mul, abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 3 / 19 ^ 8)]
  calc
    (3 / (19 : ℝ) ^ 8) *
        |(361 - slowCosineProfile R i ^ 2) ^ 5 -
          (361 - slowCosineProfile R j ^ 2) ^ 5| ≤
      (3 / (19 : ℝ) ^ 8) *
        (5 * 37 ^ 4 *
          |(361 - slowCosineProfile R i ^ 2) -
            (361 - slowCosineProfile R j ^ 2)|) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ (3 / (19 : ℝ) ^ 8) *
        (5 * 37 ^ 4 * (19 / (2 * R))) := by
      gcongr
    _ = (3 / (19 : ℝ) ^ 8 * (5 * 37 ^ 4) * (19 / 2)) / R := by ring
    _ ≤ 1 / R := div_le_div_of_nonneg_right hc hRpos.le

end
end LeanHamiltonJacobi
