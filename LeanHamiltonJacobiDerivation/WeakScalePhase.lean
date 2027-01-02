import LeanHamiltonJacobiDerivation.WeakScaleClock

/-!
# Long-time neighbor phase control on the exact weak-scale history

The native centered matter clock is selected by the action-balanced
occupation. Its phase is a carrier readout of that history, not an
independent link variable. The slow-time conclusion is limited to the
explicit interval `n ≤ R²`.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

def weakCosineMatterPhase (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.harmonicPhaseStep (1 / 19)
    (weakCosineProfile R i ^ 2 +
      supportedPopulation 100 (weakCosineProfile R) i) ^ n

theorem weak_cosine_matter_phase_unit (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) :
    Complex.normSq (weakCosineMatterPhase R n i) = 1 := by
  have hsafe := supported_population_safe_band (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
  have hk := hsafe.2.2 i
  unfold weakCosineMatterPhase
  rw [map_pow, (Stage1Native.V2.harmonic_phase_step_laws _ _ hk).1,
    one_pow]

/-- Native phase shear over `n` updates follows from the exact complex
step, with no frozen background or assigned continuum momentum. -/
theorem weak_cosine_matter_phase_neighbor_bound_at_tick
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (i : Site)
    (d : C19Neighbor) :
    ‖weakCosineMatterPhase R n i -
      weakCosineMatterPhase R n (infiniteGeometry.neighbor i d)‖ ≤
        25 * (n : ℝ) / R ^ 3 := by
  let j := infiniteGeometry.neighbor i d
  let k (x : Site) := weakCosineProfile R x ^ 2 +
    supportedPopulation 100 (weakCosineProfile R) x
  let step (x : Site) := Stage1Native.V2.harmonicPhaseStep (1 / 19) (k x)
  have hsafe := supported_population_safe_band (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
  have hi : ‖step i‖ = 1 :=
    native_phase_step_unit (1 / 19) (k i) (hsafe.2.2 i)
  have hj : ‖step j‖ = 1 :=
    native_phase_step_unit (1 / 19) (k j) (hsafe.2.2 j)
  have hstep : ‖step i - step j‖ ≤ 25 / R ^ 3 :=
    weak_cosine_matter_phase_neighbor_bound R hR i d
  change ‖(step i) ^ n - (step j) ^ n‖ ≤
    25 * (n : ℝ) / R ^ 3
  calc
    _ ≤ (n : ℝ) * ‖step i - step j‖ :=
      unit_phase_power_error hi hj n
    _ ≤ (n : ℝ) * (25 / R ^ 3) :=
      mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n)
    _ = 25 * (n : ℝ) / R ^ 3 := by ring

/-- On the stated slow interval the neighboring native matter clocks
remain long-wave relative to one lattice cell. This does not show that an
arbitrary perturbation packet stays long-wave or follows a ray. -/
theorem weak_cosine_matter_phase_neighbor_bound_slow_time
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (hn : (n : ℝ) ≤ R ^ 2)
    (i : Site) (d : C19Neighbor) :
    ‖weakCosineMatterPhase R n i -
      weakCosineMatterPhase R n (infiniteGeometry.neighbor i d)‖ ≤
        25 / R := by
  have hRpos : 0 < R := by linarith
  calc
    _ ≤ 25 * (n : ℝ) / R ^ 3 :=
      weak_cosine_matter_phase_neighbor_bound_at_tick R hR n i d
    _ ≤ 25 * R ^ 2 / R ^ 3 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
    _ = 25 / R := by field_simp [ne_of_gt hRpos]

end
end LeanHamiltonJacobi
