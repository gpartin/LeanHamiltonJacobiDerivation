import LeanHamiltonJacobiDerivation.LiveTransverseResidual
import LeanHamiltonJacobiDerivation.OccupiedSlowFamily
import LeanHamiltonJacobiDerivation.NativeForceBridge

/-!
# Link control on the exact rotating occupied history

The χ component has a common unit-modulus native clock. Its spatial link
variation is therefore the profile variation at every tick. The matter
clock depends on site and requires a separate phase-shear estimate.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

def slowCosineChiCarrier (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n *
    (slowCosineProfile R i : ℂ)

theorem slow_cosine_chi_clock_unit (n : ℕ) :
    ‖Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n‖ = 1 := by
  have hrate : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) 100 := by
    norm_num [Stage1Native.V2.centeredPhaseRateSq]
  have hsq : Complex.normSq
      (Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n) = 1 := by
    simpa using Stage1Native.V2.clock_norm 1 (1 / 19) 100 n hrate
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg
    (Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n)]

/-- The actual χ carrier's link variation remains at most 1/(4R) at every
native tick, including after arbitrarily many common clock rotations. -/
theorem slow_cosine_live_chi_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) (d : C19Neighbor) :
    ‖slowCosineChiCarrier R n i -
      slowCosineChiCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
        1 / (4 * R) := by
  have heq : slowCosineChiCarrier R n i -
      slowCosineChiCarrier R n (asDiracGeometry.neighbor i d) =
      Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n *
        ((slowCosineProfile R i -
          slowCosineProfile R (asDiracGeometry.neighbor i d) : ℝ) : ℂ) := by
    simp only [slowCosineChiCarrier]
    push_cast
    ring
  rw [heq, norm_mul, slow_cosine_chi_clock_unit, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simpa only [asDiracGeometry] using slow_cosine_neighbor_bound R hR i d

/-- The native centered harmonic root has unit magnitude in its stable band. -/
theorem native_phase_step_unit (dt k : ℝ)
    (hk : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt k) :
    ‖Stage1Native.V2.harmonicPhaseStep dt k‖ = 1 := by
  have hsq := (Stage1Native.V2.harmonic_phase_step_laws dt k hk).1
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (Stage1Native.V2.harmonicPhaseStep dt k)]

/- The telescope is the same elementary unit-phase estimate used by
`C19Airy.phase_power_error` (LeanAiryDerivation `4edef5aa3b`). We keep the
proof local because that package brings an unrelated packet dependency. -/
private theorem unit_phase_power_error {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (n : ℕ) :
    ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * ‖z - w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ,
      show z ^ n * z - w ^ n * w =
        z ^ n * (z - w) + (z ^ n - w ^ n) * w by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, hw,
      one_pow, one_mul, mul_one, Nat.cast_succ]
    linarith

/-- Amplitude mismatch and phase shear are separate contributions to a
rotating matter carrier's neighbor difference. -/
theorem unit_phase_amplitude_link {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (a b : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ‖z ^ n * (a : ℂ) - w ^ n * (b : ℂ)‖ ≤
      (n : ℝ) * a * ‖z - w‖ + |a - b| := by
  have heq : z ^ n * (a : ℂ) - w ^ n * (b : ℂ) =
      (z ^ n - w ^ n) * (a : ℂ) +
        w ^ n * ((a - b : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq]
  calc
    _ ≤ ‖(z ^ n - w ^ n) * (a : ℂ)‖ +
        ‖w ^ n * ((a - b : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖z ^ n - w ^ n‖ * a + |a - b| := by
      rw [norm_mul, norm_mul, norm_pow, hw, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (n : ℝ) * ‖z - w‖ * a + |a - b| := by
      gcongr
      exact unit_phase_power_error hz hw n
    _ = (n : ℝ) * a * ‖z - w‖ + |a - b| := by ring

/-- The exact V3.7 matter clock has a link bound expressed in terms of
the action-selected local amplitudes and one-tick phase steps. No smallness
is asserted for either term without a separate profile estimate. -/
theorem native_matter_clock_link (qi qj dt ki kj : ℝ) (n : ℕ)
    (hki : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt ki)
    (hkj : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt kj) :
    ‖Stage1Native.V2.clockAmplitude qi dt ki n -
      Stage1Native.V2.clockAmplitude qj dt kj n‖ ≤
      (n : ℝ) * Real.sqrt qi *
        ‖Stage1Native.V2.harmonicPhaseStep dt ki -
          Stage1Native.V2.harmonicPhaseStep dt kj‖ +
        |Real.sqrt qi - Real.sqrt qj| := by
  simpa only [Stage1Native.V2.clockAmplitude] using
    unit_phase_amplitude_link
      (native_phase_step_unit dt ki hki)
      (native_phase_step_unit dt kj hkj)
      (Real.sqrt qi) (Real.sqrt qj) (Real.sqrt_nonneg _) n

end
end LeanHamiltonJacobi
