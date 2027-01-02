import LeanHamiltonJacobiDerivation.WeakScaleCoupledFrame
import LeanHamiltonJacobiDerivation.AlignedTransverseChannels

/-!
# Exact matter-force row in the occupied rotating frame

The local restoring coefficient and reciprocal area response below come
from the full native force tangent. The two different carrier phases are
removed only after applying that force. This is a finite-lattice identity,
not a scalar eikonal equation or a stability theorem.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

/-- The complete transverse matter-force row on the prepared weak occupied
history, expressed in its own site clock. The native area response retains
the exact connection to neighboring site clocks. -/
theorem weak_matter_force_in_frame (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (A B : Site → ℂ) (i : Site) :
    star (weakCosineMatterPhase R n i) *
      (LeanWeakForce.fullForceTangent asDiracGeometry
        (alignedLayer (weakCosineMatterCarrier R n)
          (weakCosineChiCarrier R n))
        (alignedTransverseDirection
          (fun j => weakCosineMatterPhase R n j * A j)
          (fun j => weakChiPhase n * B j)) i).1 0 =
    -(((weakCosineProfile R i ^ 2 +
      supportedPopulation 100 (weakCosineProfile R) i : ℝ) : ℂ)) * A i -
      ((weakCosineProfile R i : ℂ) / 361) *
        (spectralRulerForce asDiracGeometry (weakAreaEnvelope R A B) i -
          ∑ d : LeanDirac.C19Neighbor,
            ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
              (1 - star (weakCosineMatterPhase R n i) *
                weakCosineMatterPhase R n
                  (asDiracGeometry.neighbor i d)) *
              weakAreaEnvelope R A B
                (asDiracGeometry.neighbor i d)) := by
  let z := weakCosineMatterPhase R n i
  let y := weakChiPhase n
  let f := weakCosineProfile R i
  let q := supportedPopulation 100 (weakCosineProfile R) i
  let S := spectralRulerForce asDiracGeometry
    (fun j => weakCosineMatterCarrier R n j * (y * B j) -
      weakCosineChiCarrier R n j *
        (weakCosineMatterPhase R n j * A j)) i
  let E := spectralRulerForce asDiracGeometry (weakAreaEnvelope R A B) i -
    ∑ d : LeanDirac.C19Neighbor,
      ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
        (1 - star z *
          weakCosineMatterPhase R n (asDiracGeometry.neighbor i d)) *
          weakAreaEnvelope R A B (asDiracGeometry.neighbor i d)
  have hz : star z * z = 1 := by
    have hu := weak_cosine_matter_phase_unit R hR n i
    simpa [z, mul_comm, hu] using Complex.mul_conj z
  have hc : star (weakCosineChiCarrier R n i) = star y * (f : ℂ) := by
    simp [weakCosineChiCarrier, Stage1Native.V2.clockAmplitude,
      weakChiPhase, y, f]
  have harea : star z * star y * S = E :=
    weak_area_stencil_two_clock_frame R hR n A B i
  have hforce := aligned_transverse_matter_force asDiracGeometry
    (weakCosineMatterCarrier R n) (weakCosineChiCarrier R n)
    (fun j => weakCosineMatterPhase R n j * A j)
    (fun j => y * B j) i
  change star z *
    (LeanWeakForce.fullForceTangent asDiracGeometry
      (alignedLayer (weakCosineMatterCarrier R n)
        (weakCosineChiCarrier R n))
      (alignedTransverseDirection
        (fun j => weakCosineMatterPhase R n j * A j)
        (fun j => y * B j)) i).1 0 =
      -(((f ^ 2 + q : ℝ) : ℂ)) * A i - ((f : ℂ) / 361) * E
  rw [hforce, weak_carrier_total_density R hR n i]
  change star z * (-(((f ^ 2 + q : ℝ) : ℂ)) * (z * A i) -
    star (weakCosineChiCarrier R n i) * S / 361) =
      -(((f ^ 2 + q : ℝ) : ℂ)) * A i - ((f : ℂ) / 361) * E
  rw [hc]
  calc
    _ = -(((f ^ 2 + q : ℝ) : ℂ)) * (star z * z) * A i -
        ((f : ℂ) / 361) * (star z * star y * S) := by ring
    _ = -(((f ^ 2 + q : ℝ) : ℂ)) * A i -
        ((f : ℂ) / 361) * E := by rw [hz, harea]; ring

end
end LeanHamiltonJacobi
