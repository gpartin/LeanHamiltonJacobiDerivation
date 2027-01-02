import LeanHamiltonJacobiDerivation.OccupiedSlowFamily

/-!
# A weak-contrast exact occupied history

The earlier occupied cosine keeps finite contrast when its width grows. Here
the same native Euler balance selects the matter occupation for a profile
whose contrast is also reduced. This is a prepared state of the unchanged
two-field action, not an inserted optical law or a formation theorem.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance

noncomputable section

def weakCosineProfile (R : ℝ) (i : Site) : ℝ :=
  37 / 2 + (slowCosineProfile R i - 37 / 2) / R ^ 2

theorem weak_cosine_band (R : ℝ) (hR : 1 ≤ R) (i : Site) :
    18 ≤ weakCosineProfile R i ∧ weakCosineProfile R i ≤ 19 := by
  have hRpos : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hR2pos : 0 < R ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := slow_cosine_band R i
  have hdown : -(1 / 2 : ℝ) ≤
      (slowCosineProfile R i - 37 / 2) / R ^ 2 := by
    apply (le_div_iff₀ hR2pos).2
    nlinarith
  have hup : (slowCosineProfile R i - 37 / 2) / R ^ 2 ≤ 1 / 2 := by
    apply (div_le_iff₀ hR2pos).2
    nlinarith
  unfold weakCosineProfile
  constructor <;> linarith

/-- One native C19 link sees inverse-cubic contrast when both the profile
width and its weak-field amplitude are scaled. -/
theorem weak_cosine_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |weakCosineProfile R i -
      weakCosineProfile R (infiniteGeometry.neighbor i d)| ≤
      1 / (4 * R ^ 3) := by
  have hRpos : 0 < R := by linarith
  have hR2pos : 0 < R ^ 2 := by positivity
  have heq : weakCosineProfile R i -
      weakCosineProfile R (infiniteGeometry.neighbor i d) =
      (slowCosineProfile R i -
        slowCosineProfile R (infiniteGeometry.neighbor i d)) / R ^ 2 := by
    unfold weakCosineProfile
    ring
  rw [heq, abs_div, abs_of_pos hR2pos]
  have hb := slow_cosine_neighbor_bound R hR i d
  apply (div_le_div_of_nonneg_right hb hR2pos.le).trans
  field_simp [ne_of_gt hRpos]
  <;> ring

theorem weak_cosine_radial_decay (R : ℝ) (hR : 1 ≤ R) (i : Site) :
    |radialLaplacian infiniteGeometry (weakCosineProfile R) i| ≤
      1 / R ^ 3 := by
  have hRpos : 0 < R := by linarith
  unfold radialLaplacian
  calc
    |∑ d : C19Neighbor, normalizedWeight d *
        (weakCosineProfile R i -
          weakCosineProfile R (infiniteGeometry.neighbor i d))| ≤
      ∑ d : C19Neighbor, |normalizedWeight d *
        (weakCosineProfile R i -
          weakCosineProfile R (infiniteGeometry.neighbor i d))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d : C19Neighbor, normalizedWeight d *
        (1 / (4 * R ^ 3)) := by
      apply Finset.sum_le_sum
      intro d _
      have hw : 0 ≤ normalizedWeight d := by
        unfold normalizedWeight
        exact div_nonneg (le_of_lt (c19_weight_positive d)) (by norm_num)
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left
        (weak_cosine_neighbor_bound R hR i d) hw
    _ = 1 / R ^ 3 := by
      rw [← Finset.sum_mul]
      have hs : (∑ d : C19Neighbor, normalizedWeight d) = 4 := by
        norm_num [normalizedWeight, c19Weight, Fin.sum_univ_succ]
      rw [hs]
      field_simp [ne_of_gt hRpos]
      <;> ring

theorem weak_cosine_radial_bound (R : ℝ) (hR : 1 ≤ R) (i : Site) :
    |radialLaplacian infiniteGeometry (weakCosineProfile R) i| ≤ 4 := by
  have hRpos : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hR3 : 1 ≤ R ^ 3 := by
    have hstep : R ^ 2 ≤ R ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg R)]
    linarith
  have hsmall : 1 / R ^ 3 ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < R ^ 3)).2 (by linarith)
  linarith [weak_cosine_radial_decay R hR i]

/-- The weak-scale family is an exact two-field occupied history under
the same centered V3.7 update. The population is solved by radial balance. -/
theorem weak_cosine_exact_occupied_step (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) :
    let f := weakCosineProfile R
    let q := rotatingLayers (1 / 19) 100 f (supportedPopulation 100 f)
    LeanEinstein.EulerStepForSitePotential
      (LeanEinstein.Stage1.incidentPotential infiniteGeometry) 1 (1 / 19)
      (q n) (q (n + 1)) (q (n + 2)) := by
  exact safe_band_exact_step (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR) n

end
end LeanHamiltonJacobi
