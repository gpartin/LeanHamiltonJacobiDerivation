import LeanHamiltonJacobiDerivation.VariableMatterTangent

/-!
# Algebraic balance required by an exact occupied rotating profile

This module solves the existing full two-field Euler condition for the
matter occupation needed to support a chosen regulator profile. The
inequalities in `supported_rotating_step` are explicit hypotheses: the
theorem does not assert that every profile satisfies them.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance

noncomputable section

#check LeanEinstein.FlatClock.flat_rotating_step_iff
#check LeanEinstein.Stage1.incident_is_native

/-- Matter occupation required by the exact rotating-profile balance. -/
def supportedPopulation (K : ℝ) (f : Site → ℝ) (i : Site) : ℝ :=
  K - 3 * (f i ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8 -
    12 * radialLaplacian infiniteGeometry f i / f i

theorem supported_population_balance (K : ℝ) (f : Site → ℝ)
    (hf : ∀ i, f i ≠ 0) (i : Site) :
    12 * radialLaplacian infiniteGeometry f i +
      (3 * (f i ^ 2 - 19 ^ 2) ^ 5 / 19 ^ 8 +
        supportedPopulation K f i - K) * f i = 0 := by
  dsimp [supportedPopulation]
  field_simp [hf i]
  ring

/-- Conditional exact live two-field history on the unchanged V3.7 action.
The required occupation is calculated from the regulator profile; positivity
and the centered clock bands must still be verified for a concrete profile. -/
theorem supported_rotating_step (h K : ℝ) (f : Site → ℝ)
    (hh : h ≠ 0) (hf : ∀ i, f i ≠ 0)
    (hocc : ∀ i, 0 ≤ supportedPopulation K f i)
    (hk : 0 ≤ V2.centeredPhaseRateSq h K)
    (hp : ∀ i, 0 ≤ V2.centeredPhaseRateSq h
      (f i ^ 2 + supportedPopulation K f i)) (n : ℕ) :
    let q := rotatingLayers h K f (supportedPopulation K f)
    LeanEinstein.EulerStepForSitePotential
      (LeanEinstein.Stage1.incidentPotential infiniteGeometry)
      1 h (q n) (q (n + 1)) (q (n + 2)) := by
  change LeanEinstein.EulerStepForSitePotential
    (LeanEinstein.Stage1.incidentPotential infiniteGeometry) 1 h
    (rotatingLayers h K f (supportedPopulation K f) n)
    (rotatingLayers h K f (supportedPopulation K f) (n + 1))
    (rotatingLayers h K f (supportedPopulation K f) (n + 2))
  rw [← show LeanEinstein.FlatClock.incident 19 =
      LeanEinstein.Stage1.incidentPotential infiniteGeometry from
    funext fun q => funext fun i => funext fun p => funext fun c =>
      LeanEinstein.Stage1.incident_is_native q i p c]
  exact (LeanEinstein.FlatClock.flat_rotating_step_iff 19 h K hh f
    (supportedPopulation K f) hocc hk hp n).2
      (fun i => supported_population_balance K f hf i)

end
end LeanHamiltonJacobi
