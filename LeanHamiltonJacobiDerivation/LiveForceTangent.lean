import LeanHamiltonJacobiDerivation.NativeForceBridge

/-!
# Exact occupied force tangent in the gravity representation

The full vector-force identity transports the provider's two-field tangent
to the incident-energy force of the unchanged V3.7 action. This is a
local derivative theorem; it is not yet an eikonal or stability theorem.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining
open LeanEinstein.Stage1.InfiniteDynamics

noncomputable section

def gravityOfVector (v : VectorLayer Site) :
    LeanEinstein.V37Substrate.State Site :=
  ⟨(fun i => (v i).1), (fun i => (v i).2)⟩

theorem vector_gravity_roundtrip (v : VectorLayer Site) :
    vectorLayer (asDiracLayer (gravityOfVector v)) = v := by
  funext i
  exact Prod.eta (v i)

theorem native_force_on_gravity_layer (v : VectorLayer Site) (i : Site) :
    vectorForce asDiracGeometry v i =
      (-(gradP (gravityOfVector v) i), -(gradC (gravityOfVector v) i)) := by
  simpa only [vector_gravity_roundtrip] using
    native_force_bridge (gravityOfVector v) i

/-- The derivative includes both matter and regulator variations, all C19
links, and the live occupied base state. The chosen direction is arbitrary. -/
theorem native_gravity_force_hasDerivAt
    (q : LeanEinstein.V37Substrate.State Site) (d : VectorLayer Site)
    (i : Site) (k : Fin 3) :
    let p := vectorLayer (asDiracLayer q)
    HasDerivAt (fun eps : ℝ =>
      -(gradP (gravityOfVector (LeanWeakForce.fullFieldLine p d eps)) i k))
      ((LeanWeakForce.fullForceTangent asDiracGeometry p d i).1 k) 0 ∧
    HasDerivAt (fun eps : ℝ =>
      -(gradC (gravityOfVector (LeanWeakForce.fullFieldLine p d eps)) i k))
      ((LeanWeakForce.fullForceTangent asDiracGeometry p d i).2 k) 0 := by
  let p := vectorLayer (asDiracLayer q)
  have h := LeanWeakForce.full_vectorForce_hasDerivAt asDiracGeometry p d i k
  have hp :
      (fun eps : ℝ => -(gradP (gravityOfVector
        (LeanWeakForce.fullFieldLine p d eps)) i k)) =
      (fun eps : ℝ =>
        (vectorForce asDiracGeometry
          (LeanWeakForce.fullFieldLine p d eps) i).1 k) := by
    funext eps
    exact (congrArg (fun x => x.1 k)
      (native_force_on_gravity_layer (LeanWeakForce.fullFieldLine p d eps) i)).symm
  have hc :
      (fun eps : ℝ => -(gradC (gravityOfVector
        (LeanWeakForce.fullFieldLine p d eps)) i k)) =
      (fun eps : ℝ =>
        (vectorForce asDiracGeometry
          (LeanWeakForce.fullFieldLine p d eps) i).2 k) := by
    funext eps
    exact (congrArg (fun x => x.2 k)
      (native_force_on_gravity_layer (LeanWeakForce.fullFieldLine p d eps) i)).symm
  dsimp only
  constructor
  · rw [hp]
    exact h.1
  · rw [hc]
    exact h.2

end
end LeanHamiltonJacobi
