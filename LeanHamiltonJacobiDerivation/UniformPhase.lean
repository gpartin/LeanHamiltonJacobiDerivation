import LeanHamiltonJacobiDerivation.NativeCharacteristic
import LeanDirac.CompleteFreeDirac

/-!
# Uniform-background phase handoff

The canonical free Dirac provider already proved the centered-time modal
dispersion and its continuous-time limit. We apply those theorems here rather
than reprove them or describe them as a varying-background eikonal law.
-/

namespace LeanHamiltonJacobi

open LeanDirac Filter Topology

noncomputable section

/-- Identify the named native rate with the action-Hessian mode square,
without supplying a second dispersion relation. -/
theorem native_rate_is_action_hessian (k : LatticeMomentum) :
    nativeRateSquared k = uniformVacuumModalSquare chi0 k := rfl

/-- The native vacuum action fixes the nonnegative rest-frequency scale. -/
theorem vacuum_phase_mass_is_native :
    (0 : ℝ) ≤ chi0 ∧ chi0 ^ 2 = chi0 ^ 2 ∧
      ∀ mass : ℝ, 0 ≤ mass → mass ^ 2 = chi0 ^ 2 → mass = chi0 :=
  canonical_native_mass_is_chi0

/-- The exact centered update has this phase relation on its stable,
uniform vacuum branch. No spatially varying background is inferred. -/
theorem vacuum_centered_phase (dt : ℝ) (k : LatticeMomentum)
    (hstable : uniformVerletStable chi0 dt k) :
    Real.cos (dt * uniformVerletAngularFrequency chi0 dt k) =
      1 - uniformVerletStabilityParameter chi0 dt k / 2 :=
  (lfm_verlet_modal_frequency_converges chi0 k).2 dt hstable

/-- The same phase frequency tends to its action-selected native rate as the
time step shrinks, while the C19 spatial error is bounded separately. -/
theorem vacuum_phase_time_limit (k : LatticeMomentum) :
    Tendsto (fun dt : ℝ => uniformVerletAngularFrequency chi0 dt k)
      (nhds 0) (nhds (uniformVacuumModalFrequency chi0 k)) :=
  (lfm_verlet_modal_frequency_converges chi0 k).1

end
end LeanHamiltonJacobi
