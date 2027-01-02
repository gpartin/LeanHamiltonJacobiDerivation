import LeanHamiltonJacobiDerivation.OccupiedSlowProfileSafety
import C19Core.Extensions.CoarseGraining.OperationalOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A nonuniform occupied profile with growing native variation scale

The cosine is a choice of initial mode, not an added potential or force.
Its occupation is solved by the existing V3.7 Euler balance. This family
has a nonzero contrast while its C19 link variation decreases with `R`.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance

noncomputable section

def slowCosineProfile (R : ℝ) (i : Site) : ℝ :=
  37 / 2 + Real.cos ((i 0 : ℝ) / R) / 4

theorem slow_cosine_band (R : ℝ) (i : Site) :
    18 ≤ slowCosineProfile R i ∧ slowCosineProfile R i ≤ 19 := by
  have hlo := Real.neg_one_le_cos ((i 0 : ℝ) / R)
  have hhi := Real.cos_le_one ((i 0 : ℝ) / R)
  unfold slowCosineProfile
  constructor <;> linarith

theorem slow_cosine_strictly_occupied (R : ℝ) (i : Site) :
    18 < slowCosineProfile R i ∧ slowCosineProfile R i < 19 := by
  have hlo := Real.neg_one_le_cos ((i 0 : ℝ) / R)
  have hhi := Real.cos_le_one ((i 0 : ℝ) / R)
  unfold slowCosineProfile
  constructor <;> linarith

private theorem axial_neighbor_jump (i : Site) (d : C19Neighbor) :
    |((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) - (i 0 : ℝ)| ≤ 1 := by
  have h : ((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) - (i 0 : ℝ) =
      (c19Coord 0 d : ℝ) := by
    simp [infiniteGeometry]
  rw [h]
  fin_cases d <;> norm_num [c19Coord]

theorem slow_cosine_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |slowCosineProfile R i -
      slowCosineProfile R (infiniteGeometry.neighbor i d)| ≤ 1 / (4 * R) := by
  have hpos : 0 < R := by linarith
  have h := Real.abs_cos_sub_cos_le ((i 0 : ℝ) / R)
    (((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) / R)
  unfold slowCosineProfile
  have heq :
      |(37 / 2 + Real.cos ((i 0 : ℝ) / R) / 4) -
        (37 / 2 + Real.cos (((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) / R) / 4)| =
      |Real.cos ((i 0 : ℝ) / R) -
        Real.cos (((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) / R)| / 4 := by
    rw [show (37 / 2 + Real.cos ((i 0 : ℝ) / R) / 4) -
      (37 / 2 + Real.cos (((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) / R) / 4) =
      (Real.cos ((i 0 : ℝ) / R) -
       Real.cos (((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) / R)) / 4 by ring]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [heq]
  have hstep := axial_neighbor_jump i d
  have hdiff :
      |(i 0 : ℝ) / R -
        (((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ) / R)| ≤ 1 / R := by
    rw [← sub_div, abs_div, abs_of_pos hpos]
    have hrev : |(i 0 : ℝ) - ((infiniteGeometry.neighbor i d 0 : ℤ) : ℝ)| ≤ 1 := by
      simpa [abs_sub_comm] using hstep
    exact div_le_div_of_nonneg_right hrev hpos.le
  have hcos := h.trans hdiff
  have h4 : 0 ≤ (4 : ℝ) := by norm_num
  convert div_le_div_of_nonneg_right hcos h4 using 1; ring

/-- The normalized C19 radial correction decays with the same scale as the
actual cosine link variation. The earlier safety estimate had discarded
this factor. -/
theorem slow_cosine_radial_decay (R : ℝ) (hR : 1 ≤ R) (i : Site) :
    |radialLaplacian infiniteGeometry (slowCosineProfile R) i| ≤ 1 / R := by
  have hpos : 0 < R := by linarith
  unfold radialLaplacian
  calc
    |∑ d : C19Neighbor, normalizedWeight d *
        (slowCosineProfile R i -
          slowCosineProfile R (infiniteGeometry.neighbor i d))| ≤
      ∑ d : C19Neighbor, |normalizedWeight d *
        (slowCosineProfile R i -
          slowCosineProfile R (infiniteGeometry.neighbor i d))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d : C19Neighbor, normalizedWeight d * (1 / (4 * R)) := by
      apply Finset.sum_le_sum
      intro d _
      have hw : 0 ≤ normalizedWeight d := by
        unfold normalizedWeight
        exact div_nonneg (le_of_lt (c19_weight_positive d)) (by norm_num)
      rw [abs_mul, abs_of_nonneg hw]
      have hb := slow_cosine_neighbor_bound R hR i d
      exact mul_le_mul_of_nonneg_left hb hw
    _ = 1 / R := by
      rw [← Finset.sum_mul]
      have hs : (∑ d : C19Neighbor, normalizedWeight d) = 4 := by
        norm_num [normalizedWeight, c19Weight, Fin.sum_univ_succ]
      rw [hs]
      field_simp

theorem slow_cosine_radial_bound (R : ℝ) (hR : 1 ≤ R) (i : Site) :
    |radialLaplacian infiniteGeometry (slowCosineProfile R) i| ≤ 4 := by
  have hpos : 0 < R := by linarith
  have hsmall : 1 / R ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  linarith [slow_cosine_radial_decay R hR i]

/-- In the exact population balance, the spatial χ spring contributes at
most 1/R to the local occupation. The coefficient 12 is the native C19
normalization, not an adjusted optical parameter. -/
theorem slow_cosine_population_radial_correction (R : ℝ) (hR : 1 ≤ R)
    (i : Site) :
    |12 * radialLaplacian infiniteGeometry (slowCosineProfile R) i /
        slowCosineProfile R i| ≤ 1 / R := by
  have hRpos : 0 < R := by linarith
  have hflo := (slow_cosine_band R i).1
  have hfpos : 0 < slowCosineProfile R i := by linarith
  have hlap := slow_cosine_radial_decay R hR i
  have habs : |12 * radialLaplacian infiniteGeometry
      (slowCosineProfile R) i / slowCosineProfile R i| =
      12 * |radialLaplacian infiniteGeometry
        (slowCosineProfile R) i| / slowCosineProfile R i := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12),
      abs_of_pos hfpos]
  rw [habs]
  apply (div_le_iff₀ hfpos).2
  have hnum : 12 * |radialLaplacian infiniteGeometry
      (slowCosineProfile R) i| ≤ 12 / R := by
    convert mul_le_mul_of_nonneg_left hlap (by norm_num : (0 : ℝ) ≤ 12)
      using 1 <;> ring
  have hden : 12 / R ≤ slowCosineProfile R i / R :=
    div_le_div_of_nonneg_right (by linarith) hRpos.le
  convert le_trans hnum hden using 1 <;> ring

/-- The exact occupied matter population differs from the local restoring
well evaluation only by the controlled native radial response. -/
theorem slow_cosine_population_local_well (R : ℝ) (hR : 1 ≤ R)
    (i : Site) :
    |supportedPopulation 100 (slowCosineProfile R) i -
      (100 - 3 * (slowCosineProfile R i ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8)| ≤
        1 / R := by
  have heq : supportedPopulation 100 (slowCosineProfile R) i -
      (100 - 3 * (slowCosineProfile R i ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8) =
      -(12 * radialLaplacian infiniteGeometry (slowCosineProfile R) i /
        slowCosineProfile R i) := by
    unfold supportedPopulation
    ring
  rw [heq, abs_neg]
  exact slow_cosine_population_radial_correction R hR i

theorem slow_cosine_exact_occupied_step (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) :
    let f := slowCosineProfile R
    let q := rotatingLayers (1 / 19) 100 f (supportedPopulation 100 f)
    LeanEinstein.EulerStepForSitePotential
      (LeanEinstein.Stage1.incidentPotential infiniteGeometry) 1 (1 / 19)
      (q n) (q (n + 1)) (q (n + 2)) := by
  exact safe_band_exact_step (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR) n

/-- On this exact occupied family the local matter and common regulator
clock-rate parameters are distinct. A one-phase ansatz cannot identify
them by definition; a wave branch must be selected from the coupled tangent. -/
theorem slow_cosine_two_clock_rates_separate (R : ℝ) (hR : 1 ≤ R)
    (i : Site) :
    100 < slowCosineProfile R i ^ 2 +
      supportedPopulation 100 (slowCosineProfile R) i := by
  have hf := (slow_cosine_band R i).1
  have hp := (supported_population_safe_band (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR)).1 i
  nlinarith

/-- The two transverse onsite restoring rates have a gap of at least 324
in native squared-rate units. This is a zero-spatial-momentum bound, not
yet a uniform gap for the full coupled spatial or time-dependent symbol. -/
theorem slow_cosine_transverse_onsite_gap (R : ℝ) (i : Site) :
    324 ≤
      (slowCosineProfile R i ^ 2 + supportedPopulation 100
        (slowCosineProfile R) i) -
      (supportedPopulation 100 (slowCosineProfile R) i +
        C19Core.CoarseGraining.calibrationWell
          (slowCosineProfile R i ^ 2)) := by
  obtain ⟨hflo, hfhi⟩ := slow_cosine_band R i
  have hx : slowCosineProfile R i ^ 2 - 19 ^ 2 ≤ 0 := by nlinarith
  have hx4 : 0 ≤ (slowCosineProfile R i ^ 2 - 19 ^ 2) ^ 4 := by positivity
  have hx5 : (slowCosineProfile R i ^ 2 - 19 ^ 2) ^ 5 ≤ 0 := by
    calc
      _ = (slowCosineProfile R i ^ 2 - 19 ^ 2) *
          (slowCosineProfile R i ^ 2 - 19 ^ 2) ^ 4 := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hx4
  have hw : C19Core.CoarseGraining.calibrationWell
      (slowCosineProfile R i ^ 2) ≤ 0 := by
    unfold C19Core.CoarseGraining.calibrationWell
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx5]) (by norm_num)
  nlinarith

end
end LeanHamiltonJacobi
