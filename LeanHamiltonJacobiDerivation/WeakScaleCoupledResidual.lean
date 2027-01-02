import LeanHamiltonJacobiDerivation.WeakScaleForceFrame
import LeanHamiltonJacobiDerivation.WeakScaleChiTime

/-!
# Full native tangent residual in the two occupied frames

The expressions below are algebraic rewritings of the complete centered
Ψ–χ tangent update on the exact prepared history. No scalar equation is
inserted. A zero native residual is an exact linearized solution; the
identity keeps the residual visible for later packet estimates.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

def weakFramedArea (R : ℝ) (n : ℕ) (A B : Site → ℂ)
    (i : Site) : ℂ :=
  spectralRulerForce asDiracGeometry (weakAreaEnvelope R A B) i -
    ∑ d : LeanDirac.C19Neighbor,
      ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
        (1 - star (weakCosineMatterPhase R n i) *
          weakCosineMatterPhase R n (asDiracGeometry.neighbor i d)) *
        weakAreaEnvelope R A B (asDiracGeometry.neighbor i d)

def weakMatterRawTime (R : ℝ) (A : ℕ → Site → ℂ)
    (n : ℕ) (i : Site) : ℂ :=
  weakCosineMatterPhase R (n + 2) i * A (n + 2) i -
    2 * weakCosineMatterPhase R (n + 1) i * A (n + 1) i +
    weakCosineMatterPhase R n i * A n i

def weakMatterFrameTime (R : ℝ) (A : ℕ → Site → ℂ)
    (n : ℕ) (i : Site) : ℂ :=
  let z := Stage1Native.V2.harmonicPhaseStep (1 / 19)
    (weakCosineProfile R i ^ 2 +
      supportedPopulation 100 (weakCosineProfile R) i)
  ((z.re : ℝ) : ℂ) *
    (A (n + 2) i - 2 * A (n + 1) i + A n i) +
    (((z.im : ℝ) : ℂ) * Complex.I) *
      (A (n + 2) i - A n i)

def weakMatterNativeForce (R : ℝ) (A B : ℕ → Site → ℂ)
    (n : ℕ) (i : Site) : ℂ :=
  (LeanWeakForce.fullForceTangent asDiracGeometry
    (alignedLayer (weakCosineMatterCarrier R n)
      (weakCosineChiCarrier R n))
    (alignedTransverseDirection
      (fun j => weakCosineMatterPhase R n j * A n j)
      (fun j => weakChiPhase n * B n j)) i).1 0

private theorem generic_carrier_residual (phase h k raw now force framed source : ℂ)
    (htime : star phase * raw + h ^ 2 * k * now = framed)
    (hforce : star phase * force = -k * now + source) :
    framed - h ^ 2 * source =
      star phase * (raw - h ^ 2 * force) := by
  calc
    framed - h ^ 2 * source =
        star phase * raw + h ^ 2 * k * now - h ^ 2 * source := by rw [← htime]
    _ = star phase * raw - h ^ 2 * (star phase * force) := by rw [hforce]; ring
    _ = star phase * (raw - h ^ 2 * force) := by ring

/-- The complete native matter residual equals the residual of its
co-rotating envelope, including the exact neighbor clock connection and
the reciprocal χ perturbation. No packet bounds are assumed. -/
theorem weak_matter_full_frame_residual (R : ℝ) (hR : 1 ≤ R)
    (A B : ℕ → Site → ℂ) (n : ℕ) (i : Site) :
    weakMatterFrameTime R A n i +
      (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) *
        ((weakCosineProfile R i : ℂ) / 361) *
        weakFramedArea R (n + 1) (A (n + 1)) (B (n + 1)) i =
      star (weakCosineMatterPhase R (n + 1) i) *
        (weakMatterRawTime R A n i -
          (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) *
            weakMatterNativeForce R A B (n + 1) i) := by
  let h : ℂ := ((1 / 19 : ℝ) : ℂ)
  let k : ℂ := ((weakCosineProfile R i ^ 2 +
    supportedPopulation 100 (weakCosineProfile R) i : ℝ) : ℂ)
  let phase := weakCosineMatterPhase R (n + 1) i
  let E := weakFramedArea R (n + 1) (A (n + 1)) (B (n + 1)) i
  have ht := weak_cosine_centered_time_split R hR n i
    (A n i) (A (n + 1) i) (A (n + 2) i)
  have htime : star phase * weakMatterRawTime R A n i +
      h ^ 2 * k * A (n + 1) i = weakMatterFrameTime R A n i := by
    convert ht using 1 <;> push_cast <;> ring
  have hf := weak_matter_force_in_frame R hR (n + 1)
    (A (n + 1)) (B (n + 1)) i
  have hforce : star phase * weakMatterNativeForce R A B (n + 1) i =
      -k * A (n + 1) i -
        ((weakCosineProfile R i : ℂ) / 361) * E := by
    exact hf
  have hres := generic_carrier_residual phase h k
    (weakMatterRawTime R A n i) (A (n + 1) i)
    (weakMatterNativeForce R A B (n + 1) i)
    (weakMatterFrameTime R A n i)
    (-((weakCosineProfile R i : ℂ) / 361) * E) htime hforce
  convert hres using 1 <;> push_cast <;> ring

end
end LeanHamiltonJacobi
