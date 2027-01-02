import LeanHamiltonJacobiDerivation.SlowLiveAreaResidual
import C19Core.Extensions.CoarseGraining.AmplitudeTangent

/-!
# Exact centered time update for the full two-field tangent

The force derivative is the native full Ψ–χ force, already proved equal to
the gravity representation of the canonical action. The centered derivative
rule is reused from C19Core, rather than defining a separate evolution law.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining
open LeanDirac

noncomputable section

private theorem matter_line_component_derivative
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt
      (fun eps : ℝ => (LeanWeakForce.fullFieldLine q d eps i).1 k)
      ((d i).1 k) 0 := by
  simpa [LeanWeakForce.fullFieldLine, vectorLayer, atSite, stateLine,
    stateOfLayer, c3Line, c3Add, c3ScaleReal] using
    ((hasDerivAt_id (0 : ℝ)).smul_const ((d i).1 k)).const_add ((q i).1 k)

private theorem regulator_line_component_derivative
    (q d : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt
      (fun eps : ℝ => (LeanWeakForce.fullFieldLine q d eps i).2 k)
      ((d i).2 k) 0 := by
  simpa [LeanWeakForce.fullFieldLine, vectorLayer, atSite, stateLine,
    stateOfLayer, c3Line, c3Add, c3ScaleReal] using
    ((hasDerivAt_id (0 : ℝ)).smul_const ((d i).2 k)).const_add ((q i).2 k)

/-- The exact centered update's directional derivative includes both field
directions and the complete native action force, at any site and component.
The preceding and current perturbations are independent arguments. -/
theorem full_native_centered_step_derivative
    (g : LeanDirac.C19Lattice Site) (h : ℝ)
    (old now dold dnow : VectorLayer Site) (i : Site) (k : Fin 3) :
    HasDerivAt (fun eps : ℝ =>
      scalarCenteredStep h
        ((LeanWeakForce.fullFieldLine old dold eps i).1 k)
        ((LeanWeakForce.fullFieldLine now dnow eps i).1 k)
        ((vectorForce g (LeanWeakForce.fullFieldLine now dnow eps) i).1 k))
      (scalarCenteredStep h ((dold i).1 k) ((dnow i).1 k)
        ((LeanWeakForce.fullForceTangent g now dnow i).1 k)) 0 ∧
    HasDerivAt (fun eps : ℝ =>
      scalarCenteredStep h
        ((LeanWeakForce.fullFieldLine old dold eps i).2 k)
        ((LeanWeakForce.fullFieldLine now dnow eps i).2 k)
        ((vectorForce g (LeanWeakForce.fullFieldLine now dnow eps) i).2 k))
      (scalarCenteredStep h ((dold i).2 k) ((dnow i).2 k)
        ((LeanWeakForce.fullForceTangent g now dnow i).2 k)) 0 := by
  have hf := LeanWeakForce.full_vectorForce_hasDerivAt g now dnow i k
  exact ⟨centered_step_derivative h
      (matter_line_component_derivative old dold i k)
      (matter_line_component_derivative now dnow i k) hf.1,
    centered_step_derivative h
      (regulator_line_component_derivative old dold i k)
      (regulator_line_component_derivative now dnow i k) hf.2⟩

end
end LeanHamiltonJacobi
