import LeanHamiltonJacobiDerivation.CoRotatingC19

/-!
# Native operator drift of the occupied site clocks

The site-clock connection is a term in the unchanged native C19 stencil.
Its accumulated value need not be small at long times. This module bounds
only its change over one native centered update, on an explicitly bounded
perturbation amplitude.
-/

namespace LeanHamiltonJacobi

noncomputable section

/-- The clock-derived correction in the exact co-rotating C19 stencil. -/
def slowCosineConnectionCorrection (R : ℝ) (n : ℕ)
    (u : Site → ℂ) (i : Site) : ℂ :=
  ∑ d : LeanDirac.C19Neighbor,
    ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
      (1 - star (slowCosineMatterPhase R n i) *
        slowCosineMatterPhase R n (asDiracGeometry.neighbor i d)) *
      u (asDiracGeometry.neighbor i d)

/-- The full C19 clock correction changes slowly per tick, even when its
accumulated phase is order one. This is an operator-coefficient estimate,
not a stability result for the coupled two-field tangent. -/
theorem slow_cosine_connection_correction_tick_drift
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (u : Site → ℂ)
    (i : Site) (U : ℝ) (hU : 0 ≤ U)
    (hu : ∀ d : LeanDirac.C19Neighbor,
      ‖u (asDiracGeometry.neighbor i d)‖ ≤ U) :
    ‖slowCosineConnectionCorrection R (n + 1) u i -
      slowCosineConnectionCorrection R n u i‖ ≤
      48 * (25 / R) * U := by
  have hRpos : 0 < R := by linarith
  have hδ : 0 ≤ 25 / R := by positivity
  let w (d : LeanDirac.C19Neighbor) : ℂ :=
    ((2 * LeanDirac.c19Weight d : ℝ) : ℂ)
  let j (d : LeanDirac.C19Neighbor) : Site :=
    asDiracGeometry.neighbor i d
  let z (m : ℕ) (x : Site) := slowCosineMatterPhase R m x
  have hterm (d : LeanDirac.C19Neighbor) :
      ‖w d * (1 - star (z (n + 1) i) * z (n + 1) (j d)) * u (j d) -
        w d * (1 - star (z n i) * z n (j d)) * u (j d)‖ ≤
      (2 * LeanDirac.c19Weight d) * (25 / R) * U := by
    have hw : 0 ≤ 2 * LeanDirac.c19Weight d := by
      unfold LeanDirac.c19Weight
      split <;> norm_num
    have heq :
        w d * (1 - star (z (n + 1) i) * z (n + 1) (j d)) * u (j d) -
          w d * (1 - star (z n i) * z n (j d)) * u (j d) =
        -(w d * ((star (z (n + 1) i) * z (n + 1) (j d)) -
          (star (z n i) * z n (j d))) * u (j d)) := by ring
    rw [heq, norm_neg, norm_mul, norm_mul,
      show ‖w d‖ = 2 * LeanDirac.c19Weight d by
        simpa only [w, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hw]]
    gcongr
    · exact slow_cosine_phase_connection_tick_drift R hR n i d
    · exact hu d
  change ‖(∑ d : LeanDirac.C19Neighbor,
      w d * (1 - star (z (n + 1) i) * z (n + 1) (j d)) * u (j d)) -
    (∑ d : LeanDirac.C19Neighbor,
      w d * (1 - star (z n i) * z n (j d)) * u (j d))‖ ≤
      48 * (25 / R) * U
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ d : LeanDirac.C19Neighbor,
        (w d * (1 - star (z (n + 1) i) * z (n + 1) (j d)) * u (j d) -
          w d * (1 - star (z n i) * z n (j d)) * u (j d))‖ ≤
      ∑ d : LeanDirac.C19Neighbor,
        ‖w d * (1 - star (z (n + 1) i) * z (n + 1) (j d)) * u (j d) -
          w d * (1 - star (z n i) * z n (j d)) * u (j d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d : LeanDirac.C19Neighbor,
        (2 * LeanDirac.c19Weight d) * (25 / R) * U := by
      apply Finset.sum_le_sum
      intro d _
      exact hterm d
    _ = 48 * (25 / R) * U := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hs : (∑ d : LeanDirac.C19Neighbor,
          2 * LeanDirac.c19Weight d) = (48 : ℝ) := by
        norm_num [LeanDirac.c19Weight, Fin.sum_univ_succ]
      rw [hs]

end
end LeanHamiltonJacobi
