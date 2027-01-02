import LeanHamiltonJacobiDerivation.WeakScaleProfile
import LeanHamiltonJacobiDerivation.SlowPopulationLinks

/-!
# Clock variation on the exact weak-scale occupied history

All coefficients below are computed from the V3.7 radial balance. The
inverse-cubic scale is a property of a selected family of initial modes,
not a change to the action or a supplied optical coefficient.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

theorem weak_cosine_population_radial_correction (R : ℝ) (hR : 1 ≤ R)
    (i : Site) :
    |12 * radialLaplacian infiniteGeometry (weakCosineProfile R) i /
      weakCosineProfile R i| ≤ 1 / R ^ 3 := by
  have hRpos : 0 < R := by linarith
  have hR3pos : 0 < R ^ 3 := by positivity
  have hflo := (weak_cosine_band R hR i).1
  have hfpos : 0 < weakCosineProfile R i := by linarith
  have hlap := weak_cosine_radial_decay R hR i
  have habs : |12 * radialLaplacian infiniteGeometry
      (weakCosineProfile R) i / weakCosineProfile R i| =
      12 * |radialLaplacian infiniteGeometry
        (weakCosineProfile R) i| / weakCosineProfile R i := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
      abs_of_pos hfpos]
  rw [habs]
  apply (div_le_iff₀ hfpos).2
  have hnum : 12 * |radialLaplacian infiniteGeometry
      (weakCosineProfile R) i| ≤ 12 / R ^ 3 := by
    convert mul_le_mul_of_nonneg_left hlap (by norm_num : (0 : ℝ) ≤ 12)
      using 1 <;> ring
  have hden : 12 / R ^ 3 ≤ weakCosineProfile R i / R ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) hR3pos.le
  convert le_trans hnum hden using 1 <;> ring

theorem weak_cosine_displacement_link (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |(361 - weakCosineProfile R i ^ 2) -
      (361 - weakCosineProfile R (infiniteGeometry.neighbor i d) ^ 2)| ≤
        19 / (2 * R ^ 3) := by
  let j := infiniteGeometry.neighbor i d
  obtain ⟨hilo, hihi⟩ := weak_cosine_band R hR i
  obtain ⟨hjlo, hjhi⟩ := weak_cosine_band R hR j
  have hsum : 0 ≤ weakCosineProfile R j + weakCosineProfile R i := by
    linarith
  have hsumhi : weakCosineProfile R j + weakCosineProfile R i ≤ 38 := by
    linarith
  have heq : (361 - weakCosineProfile R i ^ 2) -
      (361 - weakCosineProfile R j ^ 2) =
      (weakCosineProfile R j - weakCosineProfile R i) *
        (weakCosineProfile R j + weakCosineProfile R i) := by ring
  rw [heq, abs_mul, abs_of_nonneg hsum]
  calc
    |weakCosineProfile R j - weakCosineProfile R i| *
        (weakCosineProfile R j + weakCosineProfile R i) ≤
      |weakCosineProfile R i - weakCosineProfile R j| * 38 := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hsumhi (abs_nonneg _)
    _ ≤ (1 / (4 * R ^ 3)) * 38 :=
      mul_le_mul_of_nonneg_right
        (weak_cosine_neighbor_bound R hR i d) (by norm_num)
    _ = 19 / (2 * R ^ 3) := by ring

theorem weak_cosine_well_link (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |3 * (361 - weakCosineProfile R i ^ 2) ^ 5 / 19 ^ 8 -
      3 * (361 - weakCosineProfile R
        (infiniteGeometry.neighbor i d) ^ 2) ^ 5 / 19 ^ 8| ≤
        1 / R ^ 3 := by
  let j := infiniteGeometry.neighbor i d
  obtain ⟨hilo, hihi⟩ := weak_cosine_band R hR i
  obtain ⟨hjlo, hjhi⟩ := weak_cosine_band R hR j
  have hix0 : 0 ≤ 361 - weakCosineProfile R i ^ 2 := by nlinarith
  have hix37 : 361 - weakCosineProfile R i ^ 2 ≤ 37 := by nlinarith
  have hjx0 : 0 ≤ 361 - weakCosineProfile R j ^ 2 := by nlinarith
  have hjx37 : 361 - weakCosineProfile R j ^ 2 ≤ 37 := by nlinarith
  have hp := fifth_power_link_bound
    (361 - weakCosineProfile R i ^ 2)
    (361 - weakCosineProfile R j ^ 2)
    hix0 hix37 hjx0 hjx37
  have hd := weak_cosine_displacement_link R hR i d
  have hRpos : 0 < R := by linarith
  have hR3pos : 0 < R ^ 3 := by positivity
  have hc : 3 / (19 : ℝ) ^ 8 * (5 * 37 ^ 4) * (19 / 2) ≤ 1 := by
    norm_num
  have heq : 3 * (361 - weakCosineProfile R i ^ 2) ^ 5 / 19 ^ 8 -
      3 * (361 - weakCosineProfile R j ^ 2) ^ 5 / 19 ^ 8 =
      (3 / (19 : ℝ) ^ 8) *
        ((361 - weakCosineProfile R i ^ 2) ^ 5 -
          (361 - weakCosineProfile R j ^ 2) ^ 5) := by ring
  rw [heq, abs_mul, abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 3 / 19 ^ 8)]
  calc
    (3 / (19 : ℝ) ^ 8) *
        |(361 - weakCosineProfile R i ^ 2) ^ 5 -
          (361 - weakCosineProfile R j ^ 2) ^ 5| ≤
      (3 / (19 : ℝ) ^ 8) *
        (5 * 37 ^ 4 *
          |(361 - weakCosineProfile R i ^ 2) -
            (361 - weakCosineProfile R j ^ 2)|) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ (3 / (19 : ℝ) ^ 8) *
        (5 * 37 ^ 4 * (19 / (2 * R ^ 3))) := by
      gcongr
    _ = (3 / (19 : ℝ) ^ 8 * (5 * 37 ^ 4) * (19 / 2)) / R ^ 3 := by ring
    _ ≤ 1 / R ^ 3 := div_le_div_of_nonneg_right hc hR3pos.le

/-- The exact χ balance supplies the matter occupation; its neighbor
variation inherits the weak-profile scale. -/
theorem weak_cosine_population_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |supportedPopulation 100 (weakCosineProfile R) i -
      supportedPopulation 100 (weakCosineProfile R)
        (infiniteGeometry.neighbor i d)| ≤ 3 / R ^ 3 := by
  let j := infiniteGeometry.neighbor i d
  let A (k : Site) : ℝ :=
    3 * (361 - weakCosineProfile R k ^ 2) ^ 5 / 19 ^ 8
  let B (k : Site) : ℝ :=
    12 * radialLaplacian infiniteGeometry (weakCosineProfile R) k /
      weakCosineProfile R k
  have hform (k : Site) :
      supportedPopulation 100 (weakCosineProfile R) k =
        100 + A k - B k := by
    dsimp [supportedPopulation, A, B]
    ring
  have hA : |A i - A j| ≤ 1 / R ^ 3 :=
    weak_cosine_well_link R hR i d
  have hBi : |B i| ≤ 1 / R ^ 3 :=
    weak_cosine_population_radial_correction R hR i
  have hBj : |B j| ≤ 1 / R ^ 3 :=
    weak_cosine_population_radial_correction R hR j
  have hB : |B i - B j| ≤ 2 / R ^ 3 := by
    calc
      _ ≤ |B i| + |B j| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (B i) (0 : ℝ) (B j))
      _ ≤ 1 / R ^ 3 + 1 / R ^ 3 := add_le_add hBi hBj
      _ = 2 / R ^ 3 := by ring
  rw [hform i, hform j]
  have heq : (100 + A i - B i) - (100 + A j - B j) =
      (A i - A j) - (B i - B j) := by ring
  rw [heq]
  calc
    _ ≤ |A i - A j| + |B i - B j| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (A i - A j) (0 : ℝ) (B i - B j))
    _ ≤ 1 / R ^ 3 + 2 / R ^ 3 := add_le_add hA hB
    _ = 3 / R ^ 3 := by ring

/-- The action-selected occupied matter clock, not a supplied optical
coefficient, varies at inverse-cubic native scale across each C19 link. -/
theorem weak_cosine_matter_rate_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |(weakCosineProfile R i ^ 2 +
        supportedPopulation 100 (weakCosineProfile R) i) -
      (weakCosineProfile R (infiniteGeometry.neighbor i d) ^ 2 +
        supportedPopulation 100 (weakCosineProfile R)
          (infiniteGeometry.neighbor i d))| ≤ 25 / (2 * R ^ 3) := by
  let j := infiniteGeometry.neighbor i d
  let fi := weakCosineProfile R i
  let fj := weakCosineProfile R j
  let qi := supportedPopulation 100 (weakCosineProfile R) i
  let qj := supportedPopulation 100 (weakCosineProfile R) j
  have hRpos : 0 < R := by linarith
  have hflo : 0 ≤ fi := by dsimp [fi]; linarith [(weak_cosine_band R hR i).1]
  have hjlo : 0 ≤ fj := by dsimp [fj]; linarith [(weak_cosine_band R hR j).1]
  have hsum : |fi + fj| ≤ 38 := by
    rw [abs_of_nonneg (add_nonneg hflo hjlo)]
    dsimp [fi, fj]
    linarith [(weak_cosine_band R hR i).2, (weak_cosine_band R hR j).2]
  have hlink : |fi - fj| ≤ 1 / (4 * R ^ 3) :=
    weak_cosine_neighbor_bound R hR i d
  have hsq : |fi ^ 2 - fj ^ 2| ≤ 19 / (2 * R ^ 3) := by
    rw [show fi ^ 2 - fj ^ 2 = (fi - fj) * (fi + fj) by ring, abs_mul]
    calc
      |fi - fj| * |fi + fj| ≤ (1 / (4 * R ^ 3)) * |fi + fj| :=
        mul_le_mul_of_nonneg_right hlink (abs_nonneg _)
      _ ≤ (1 / (4 * R ^ 3)) * 38 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 19 / (2 * R ^ 3) := by ring
  have hq : |qi - qj| ≤ 3 / R ^ 3 :=
    weak_cosine_population_neighbor_bound R hR i d
  change |(fi ^ 2 + qi) - (fj ^ 2 + qj)| ≤ 25 / (2 * R ^ 3)
  have heq : (fi ^ 2 + qi) - (fj ^ 2 + qj) =
      (fi ^ 2 - fj ^ 2) + (qi - qj) := by ring
  rw [heq]
  calc
    _ ≤ |fi ^ 2 - fj ^ 2| + |qi - qj| := abs_add_le _ _
    _ ≤ 19 / (2 * R ^ 3) + 3 / R ^ 3 := add_le_add hsq hq
    _ = 25 / (2 * R ^ 3) := by ring

/-- The complex native centered clock step inherits the same scale. Its
accumulation across many ticks remains a separate phase estimate. -/
theorem weak_cosine_matter_phase_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    ‖Stage1Native.V2.harmonicPhaseStep (1 / 19)
        (weakCosineProfile R i ^ 2 +
          supportedPopulation 100 (weakCosineProfile R) i) -
      Stage1Native.V2.harmonicPhaseStep (1 / 19)
        (weakCosineProfile R (infiniteGeometry.neighbor i d) ^ 2 +
          supportedPopulation 100 (weakCosineProfile R)
            (infiniteGeometry.neighbor i d))‖ ≤ 25 / R ^ 3 := by
  let j := infiniteGeometry.neighbor i d
  let k (x : Site) := weakCosineProfile R x ^ 2 +
    supportedPopulation 100 (weakCosineProfile R) x
  have hband (x : Site) : 421 ≤ k x ∧ k x ≤ 465 := by
    obtain ⟨flo, fhi⟩ := weak_cosine_band R hR x
    obtain ⟨qlo, qhi⟩ := supported_population_bounds
      (weakCosineProfile R) (weak_cosine_band R hR)
      (weak_cosine_radial_bound R hR) x
    dsimp [k]
    constructor <;> nlinarith
  have hrate : |k i - k j| ≤ 25 / (2 * R ^ 3) :=
    weak_cosine_matter_rate_neighbor_bound R hR i d
  change ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) (k i) -
    Stage1Native.V2.harmonicPhaseStep (1 / 19) (k j)‖ ≤ 25 / R ^ 3
  calc
    _ ≤ 2 * |k i - k j| := native_phase_step_link_on_occupied_band
      (k i) (k j) (hband i).1 (hband i).2 (hband j).1 (hband j).2
    _ ≤ 2 * (25 / (2 * R ^ 3)) :=
      mul_le_mul_of_nonneg_left hrate (by norm_num)
    _ = 25 / R ^ 3 := by ring

end
end LeanHamiltonJacobi
