import LeanWeakForceDerivation.FullSpatialTangent
import LeanHamiltonJacobiDerivation.LiveOccupiedProfile

/-!
# Cross-representation two-field tangent on an occupied radial background

The imported derivative retains every complex component of both fields and
all C19 transported channels. The gravity and WeakForce libraries currently
use distinct Lean state/lattice structures. The explicit field and geometry
maps below identify their data; an equality of their force formulas is a
separate, still required theorem. Hence this is a tangent on translated data,
not yet a linearization certificate for the exact gravity history.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance
open LeanDirac C19Core.CoarseGraining
open Filter Topology Set

noncomputable section

#check LeanWeakForce.full_vectorForce_hasDerivAt

def asDiracLayer (q : LeanEinstein.V37Substrate.State Site) :
    LeanDirac.State Site := ⟨q.psi, q.chi⟩

def asDiracGeometry : LeanDirac.C19Lattice Site where
  neighbor := infiniteGeometry.neighbor
  neighbor_reverse := by
    intro i d
    change infiniteGeometry.neighbor
      (infiniteGeometry.neighbor i d)
      (LeanEinstein.V37Substrate.c19Reverse d) = i
    exact infiniteGeometry.neighbor_reverse i d

theorem occupied_radial_full_tangent
    (r ρ : Site → ℝ) (n : ℕ)
    (d : VectorLayer Site) (i : Site) (k : Fin 3) :
    let q := vectorLayer (asDiracLayer (rotatingLayers (1 / 19) 0 r ρ n))
    HasDerivAt (fun eps : ℝ =>
      (vectorForce asDiracGeometry (LeanWeakForce.fullFieldLine q d eps) i).1 k)
      ((LeanWeakForce.fullForceTangent asDiracGeometry q d i).1 k) 0 ∧
    HasDerivAt (fun eps : ℝ =>
      (vectorForce asDiracGeometry (LeanWeakForce.fullFieldLine q d eps) i).2 k)
      ((LeanWeakForce.fullForceTangent asDiracGeometry q d i).2 k) 0 := by
  exact LeanWeakForce.full_vectorForce_hasDerivAt asDiracGeometry
    (vectorLayer (asDiracLayer (rotatingLayers (1 / 19) 0 r ρ n))) d i k

/-- The exact occupied history and the tangent of the translated WeakForce
data coexist. The equality of the two representations' forces is open. -/
theorem live_occupied_background_with_translated_tangent :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ N, 0 < N → N ≤ δ →
      ∃ r : Site → ℝ,
        let ρ := fun i => LeanEinstein.FlatClock.RunningBody.bath +
          LeanEinstein.V37EightSiteScreening.matter N i
        LeanEinstein.Stage1.FreelyEvolves (1 / 19)
          (rotatingLayers (1 / 19) 0 r ρ) ∧
        (∀ (i : Site), i ∈ LeanEinstein.exteriorUnitCore → r i < 10) ∧
        Tendsto r cofinite (𝓝 10) ∧
        ∀ (n : ℕ) (d : VectorLayer Site) (i : Site) (k : Fin 3),
          let q := vectorLayer (asDiracLayer (rotatingLayers (1 / 19) 0 r ρ n))
          HasDerivAt (fun eps : ℝ =>
            (vectorForce asDiracGeometry (LeanWeakForce.fullFieldLine q d eps) i).1 k)
            ((LeanWeakForce.fullForceTangent asDiracGeometry q d i).1 k) 0 ∧
          HasDerivAt (fun eps : ℝ =>
            (vectorForce asDiracGeometry (LeanWeakForce.fullFieldLine q d eps) i).2 k)
            ((LeanWeakForce.fullForceTangent asDiracGeometry q d i).2 k) 0 := by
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
