import LeanWeakForceDerivation.FullSpatialTangent
import LeanHamiltonJacobiDerivation.LiveOccupiedProfile

/-!
# Full two-field tangent on the exact occupied radial background

The imported derivative retains every complex component of both native
fields and the complete C19 transported channels. It is applied to the
same exact history supplied by `live_occupied_radial_background`.
This is a linearization certificate, not an eikonal residual bound.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance
open LeanDirac C19Core.CoarseGraining
open Filter Topology Set

noncomputable section

#check LeanWeakForce.full_vectorForce_hasDerivAt

theorem occupied_radial_full_tangent
    (r ρ : Site → ℝ) (n : ℕ)
    (d : VectorLayer Site) (i : Site) (k : Fin 3) :
    let q := vectorLayer (rotatingLayers (1 / 19) 0 r ρ n)
    HasDerivAt (fun eps : ℝ =>
      (vectorForce infiniteGeometry (LeanWeakForce.fullFieldLine q d eps) i).1 k)
      ((LeanWeakForce.fullForceTangent infiniteGeometry q d i).1 k) 0 ∧
    HasDerivAt (fun eps : ℝ =>
      (vectorForce infiniteGeometry (LeanWeakForce.fullFieldLine q d eps) i).2 k)
      ((LeanWeakForce.fullForceTangent infiniteGeometry q d i).2 k) 0 := by
  exact LeanWeakForce.full_vectorForce_hasDerivAt infiniteGeometry
    (vectorLayer (rotatingLayers (1 / 19) 0 r ρ n)) d i k

/-- One witness now supplies both the exact occupied native evolution and
its complete action-derived tangent at every site and time layer. -/
theorem live_occupied_background_with_tangent :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ N, 0 < N → N ≤ δ →
      ∃ r : Site → ℝ,
        let ρ := fun i => LeanEinstein.FlatClock.RunningBody.bath +
          LeanEinstein.V37EightSiteScreening.matter N i
        LeanEinstein.Stage1.FreelyEvolves (1 / 19)
          (rotatingLayers (1 / 19) 0 r ρ) ∧
        (∀ (i : Site), i ∈ LeanEinstein.exteriorUnitCore → r i < 10) ∧
        Tendsto r cofinite (𝓝 10) ∧
        ∀ (n : ℕ) (d : VectorLayer Site) (i : Site) (k : Fin 3),
          let q := vectorLayer (rotatingLayers (1 / 19) 0 r ρ n)
          HasDerivAt (fun eps : ℝ =>
            (vectorForce infiniteGeometry (LeanWeakForce.fullFieldLine q d eps) i).1 k)
            ((LeanWeakForce.fullForceTangent infiniteGeometry q d i).1 k) 0 ∧
          HasDerivAt (fun eps : ℝ =>
            (vectorForce infiniteGeometry (LeanWeakForce.fullFieldLine q d eps) i).2 k)
            ((LeanWeakForce.fullForceTangent infiniteGeometry q d i).2 k) 0 := by
  obtain ⟨δ, hδ, hbody⟩ := live_occupied_radial_background
  refine ⟨δ, hδ, ?_⟩
  intro N hN hsmall
  obtain ⟨r, hrun, hcore, hfar⟩ := hbody N hN hsmall
  refine ⟨r, hrun, hcore, hfar, ?_⟩
  intro n d i k
  exact occupied_radial_full_tangent r
    (fun j => LeanEinstein.FlatClock.RunningBody.bath +
      LeanEinstein.V37EightSiteScreening.matter N j) n d i k

end
end LeanHamiltonJacobi
