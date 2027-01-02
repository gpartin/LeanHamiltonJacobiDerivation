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

/-- The exact screened profile from the gravity provider flattens uniformly
as its native source population tends to zero. This quantifies why that
particular small-source limit alone cannot retain a finite variable clock. -/
theorem screened_body_uniform_small_source :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ N, 0 < N → N ≤ δ →
      ∃ r : Site → ℝ,
        (∀ i, |r i - 10| ≤ N) ∧
        (∀ i, LeanEinstein.FlatClock.load 19
          (fun j => LeanEinstein.FlatClock.RunningBody.bath +
            LeanEinstein.V37EightSiteScreening.matter N j) r i = 0) := by
  obtain ⟨δ, hδ, hprofile⟩ := LeanEinstein.FlatClock.RunningBody.profile
  refine ⟨δ, hδ, ?_⟩
  intro N hN hsmall
  obtain ⟨u, box, row⟩ := hprofile N hN hsmall
  refine ⟨fun i => 10 - u i, ?_, row⟩
  intro i
  have hR := LeanEinstein.lattice_radius_nonnegative i
  have hW : LeanEinstein.FlatClock.RunningBody.W i ≤ 1 := by
    unfold LeanEinstein.FlatClock.RunningBody.W
    have hbase : 0 ≤ 16 / (16 + LeanEinstein.latticeRadius i) := by positivity
    have hle : 16 / (16 + LeanEinstein.latticeRadius i) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    exact pow_le_one₀ hbase hle
  have hu : u i ≤ N :=
    (box i).2.trans (mul_le_of_le_one_right hN.le hW)
  have heq : (10 - u i) - 10 = -u i := by ring
  rw [heq, abs_neg, abs_of_nonneg (box i).1]
  exact hu

end
end LeanHamiltonJacobi
