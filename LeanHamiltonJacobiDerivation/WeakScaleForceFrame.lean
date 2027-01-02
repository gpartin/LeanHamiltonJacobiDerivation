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

/-- The reciprocal χ-force row in its own clock frame. The direct native
χ spring survives as a spatial term, and the same area envelope appears
with the opposite adjoint coefficient. -/
theorem weak_chi_force_in_frame (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (A B : Site → ℂ) (i : Site) :
    star (weakChiPhase n) *
      (LeanWeakForce.fullForceTangent asDiracGeometry
        (alignedLayer (weakCosineMatterCarrier R n)
          (weakCosineChiCarrier R n))
        (alignedTransverseDirection
          (fun j => weakCosineMatterPhase R n j * A j)
          (fun j => weakChiPhase n * B j)) i).2 0 =
    -(((supportedPopulation 100 (weakCosineProfile R) i +
      calibrationWell (weakCosineProfile R i ^ 2) : ℝ) : ℂ)) * B i +
      ((Real.sqrt (supportedPopulation 100 (weakCosineProfile R) i) : ℂ) / 361) *
        (spectralRulerForce asDiracGeometry (weakAreaEnvelope R A B) i -
          ∑ d : LeanDirac.C19Neighbor,
            ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
              (1 - star (weakCosineMatterPhase R n i) *
                weakCosineMatterPhase R n
                  (asDiracGeometry.neighbor i d)) *
              weakAreaEnvelope R A B
                (asDiracGeometry.neighbor i d)) +
      spectralRulerForce asDiracGeometry B i := by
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
  have hsafe := supported_population_safe_band (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
  have hp : Complex.normSq (weakCosineMatterCarrier R n i) = q := by
    exact LeanEinstein.infinite_clock_density _ _ _ n
      (hsafe.1 i) (hsafe.2.2 i)
  have htotal := weak_carrier_total_density R hR n i
  rw [hp] at htotal
  have hc : Complex.normSq (weakCosineChiCarrier R n i) = f ^ 2 := by
    change q + Complex.normSq (weakCosineChiCarrier R n i) = f ^ 2 + q at htotal
    linarith
  have hpu : star (weakCosineMatterCarrier R n i) =
      star z * (Real.sqrt q : ℂ) := by
    simp [weakCosineMatterCarrier, Stage1Native.V2.clockAmplitude,
      weakCosineMatterPhase, z, q]
  have hy : star y * y = 1 := by
    have hu := weak_chi_phase_unit n
    simpa [y, mul_comm, hu] using Complex.mul_conj y
  have harea : star z * star y * S = E :=
    weak_area_stencil_two_clock_frame R hR n A B i
  have hspring : star y *
      spectralRulerForce asDiracGeometry (fun j => y * B j) i =
      spectralRulerForce asDiracGeometry B i := by
    rw [weak_spectral_const_mul]
    calc
      _ = (star y * y) * spectralRulerForce asDiracGeometry B i := by ring
      _ = _ := by rw [hy]; ring
  have hforce := aligned_transverse_regulator_force asDiracGeometry
    (weakCosineMatterCarrier R n) (weakCosineChiCarrier R n)
    (fun j => weakCosineMatterPhase R n j * A j)
    (fun j => y * B j) i
  change star y *
    (LeanWeakForce.fullForceTangent asDiracGeometry
      (alignedLayer (weakCosineMatterCarrier R n)
        (weakCosineChiCarrier R n))
      (alignedTransverseDirection
        (fun j => weakCosineMatterPhase R n j * A j)
        (fun j => y * B j)) i).2 0 =
      -(((q + calibrationWell (f ^ 2) : ℝ) : ℂ)) * B i +
        ((Real.sqrt q : ℂ) / 361) * E +
        spectralRulerForce asDiracGeometry B i
  rw [hforce, hp, hc]
  change star y *
    (-(((q + calibrationWell (f ^ 2) : ℝ) : ℂ)) * (y * B i) +
      star (weakCosineMatterCarrier R n i) * S / 361 +
      spectralRulerForce asDiracGeometry (fun j => y * B j) i) =
        -(((q + calibrationWell (f ^ 2) : ℝ) : ℂ)) * B i +
          ((Real.sqrt q : ℂ) / 361) * E +
          spectralRulerForce asDiracGeometry B i
  rw [hpu]
  calc
    _ = -(((q + calibrationWell (f ^ 2) : ℝ) : ℂ)) *
          (star y * y) * B i +
        ((Real.sqrt q : ℂ) / 361) * (star z * star y * S) +
        star y * spectralRulerForce asDiracGeometry
          (fun j => y * B j) i := by ring
    _ = _ := by rw [hy, harea, hspring]; ring

end
end LeanHamiltonJacobi
