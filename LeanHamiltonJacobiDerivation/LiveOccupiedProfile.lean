import LeanGravityDerivation.Stage1.RadialProfile
import LeanHamiltonJacobiDerivation.OccupiedProfileBalance

/-!
# An existing exact occupied nonuniform background

The gravity proof supplies a screened, matter-occupied regulator profile.
We explicitly transport its Euler certificate to the canonical C19Core
incident potential. This supplies the live background needed for the later
characteristic calculation, but does not itself prove an eikonal law.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance
open Filter Topology Set

noncomputable section

#check LeanEinstein.FlatClock.RunningBody.fixed_bath_body
#check LeanEinstein.Stage1.incident_is_native

theorem occupied_profile_native_step (r ρ : Site → ℝ)
    (hflat : ∀ n, LeanEinstein.EulerStepForSitePotential
      (LeanEinstein.FlatClock.incident 19) 1 (1 / 19)
      (rotatingLayers (1 / 19) 0 r ρ n)
      (rotatingLayers (1 / 19) 0 r ρ (n + 1))
      (rotatingLayers (1 / 19) 0 r ρ (n + 2))) :
    LeanEinstein.Stage1.FreelyEvolves (1 / 19)
      (rotatingLayers (1 / 19) 0 r ρ) := by
  intro n
  have same : LeanEinstein.FlatClock.incident 19 =
      LeanEinstein.Stage1.incidentPotential infiniteGeometry :=
    funext fun q => funext fun i => funext fun p => funext fun c =>
      LeanEinstein.Stage1.incident_is_native q i p c
  rw [← same]
  exact hflat n

/-- The imported screened body produces an exact occupied two-field native
history with a spatial χ depression and a nontrivial far-field limit. -/
theorem live_occupied_radial_background :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ N, 0 < N → N ≤ δ →
      ∃ r : Site → ℝ,
        let ρ := fun i => LeanEinstein.FlatClock.RunningBody.bath +
          LeanEinstein.V37EightSiteScreening.matter N i
        LeanEinstein.Stage1.FreelyEvolves (1 / 19)
          (rotatingLayers (1 / 19) 0 r ρ) ∧
        (∀ (i : Site), i ∈ LeanEinstein.exteriorUnitCore → r i < 10) ∧
        Tendsto r cofinite (𝓝 10) := by
  obtain ⟨δ, hδ, hbody⟩ := LeanEinstein.FlatClock.RunningBody.fixed_bath_body
  refine ⟨δ, hδ, ?_⟩
  intro N hN hsmall
  obtain ⟨r, hsteps, _hreadings, hcore, hfar, _hfalloff⟩ :=
    hbody N hN hsmall
  refine ⟨r, ?_, hcore, hfar⟩
  exact occupied_profile_native_step r
    (fun i => LeanEinstein.FlatClock.RunningBody.bath +
      LeanEinstein.V37EightSiteScreening.matter N i) hsteps

end
end LeanHamiltonJacobi
