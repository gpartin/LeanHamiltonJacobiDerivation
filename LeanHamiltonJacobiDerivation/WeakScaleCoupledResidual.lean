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

-- The two expanded native C19 tangent expressions require more elaboration
-- heartbeats than the default, even though the proofs below use factored
-- identities and avoid unfolding the full lattice operator.
set_option maxHeartbeats 1000000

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
  have hcoef : h ^ 2 * k =
      (((1 / 19 : ℝ) ^ 2 * (weakCosineProfile R i ^ 2 +
        supportedPopulation 100 (weakCosineProfile R) i) : ℝ) : ℂ) := by
    dsimp [h, k]
    push_cast
    ring
  have htime : star phase * weakMatterRawTime R A n i +
      h ^ 2 * k * A (n + 1) i = weakMatterFrameTime R A n i := by
    rw [hcoef]
    simpa only [phase, weakMatterRawTime, weakMatterFrameTime] using ht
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
  have hh : h ^ 2 = (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) := by
    dsimp [h]
    push_cast
    ring
  rw [← hh]
  change weakMatterFrameTime R A n i +
      h ^ 2 * ((weakCosineProfile R i : ℂ) / 361) * E =
    star phase * (weakMatterRawTime R A n i -
      h ^ 2 * weakMatterNativeForce R A B (n + 1) i)
  calc
    _ = weakMatterFrameTime R A n i -
        h ^ 2 * (-((weakCosineProfile R i : ℂ) / 361) * E) := by ring
    _ = _ := hres

def weakChiRawTime (B : ℕ → Site → ℂ) (n : ℕ) (i : Site) : ℂ :=
  weakChiPhase (n + 2) * B (n + 2) i -
    2 * weakChiPhase (n + 1) * B (n + 1) i +
    weakChiPhase n * B n i

def weakChiFrameTime (B : ℕ → Site → ℂ) (n : ℕ) (i : Site) : ℂ :=
  let z := Stage1Native.V2.harmonicPhaseStep (1 / 19) 100
  ((z.re : ℝ) : ℂ) *
    (B (n + 2) i - 2 * B (n + 1) i + B n i) +
    (((z.im : ℝ) : ℂ) * Complex.I) *
      (B (n + 2) i - B n i)

def weakChiNativeForce (R : ℝ) (A B : ℕ → Site → ℂ)
    (n : ℕ) (i : Site) : ℂ :=
  (LeanWeakForce.fullForceTangent asDiracGeometry
    (alignedLayer (weakCosineMatterCarrier R n)
      (weakCosineChiCarrier R n))
    (alignedTransverseDirection
      (fun j => weakCosineMatterPhase R n j * A n j)
      (fun j => weakChiPhase n * B n j)) i).2 0

/-- The reciprocal χ native residual in its own clock frame. Its radial
onsite mismatch, area response, and independent C19 spring all remain
visible. The mismatch has the inverse-cubic bound proved earlier. -/
theorem weak_chi_full_frame_residual (R : ℝ) (hR : 1 ≤ R)
    (A B : ℕ → Site → ℂ) (n : ℕ) (i : Site) :
    weakChiFrameTime B n i +
      (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) *
        (((supportedPopulation 100 (weakCosineProfile R) i +
          calibrationWell (weakCosineProfile R i ^ 2) - 100 : ℝ) : ℂ)) *
        B (n + 1) i -
      (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) *
        ((Real.sqrt (supportedPopulation 100 (weakCosineProfile R) i) : ℂ) / 361) *
        weakFramedArea R (n + 1) (A (n + 1)) (B (n + 1)) i -
      (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) *
        spectralRulerForce asDiracGeometry (B (n + 1)) i =
      star (weakChiPhase (n + 1)) *
        (weakChiRawTime B n i -
          (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) *
            weakChiNativeForce R A B (n + 1) i) := by
  let h : ℂ := ((1 / 19 : ℝ) : ℂ)
  let k : ℂ := (100 : ℂ)
  let y := weakChiPhase (n + 1)
  let f := weakCosineProfile R i
  let q := supportedPopulation 100 (weakCosineProfile R) i
  let E := weakFramedArea R (n + 1) (A (n + 1)) (B (n + 1)) i
  let spring := spectralRulerForce asDiracGeometry (B (n + 1)) i
  let δ : ℂ := ((q + calibrationWell (f ^ 2) - 100 : ℝ) : ℂ)
  let source := -δ * B (n + 1) i +
    ((Real.sqrt q : ℂ) / 361) * E + spring
  have ht := weak_chi_centered_time_split n
    (B n i) (B (n + 1) i) (B (n + 2) i)
  have hcoef : h ^ 2 * k = (((1 / 19 : ℝ) ^ 2 * 100 : ℝ) : ℂ) := by
    dsimp [h, k]
    push_cast
    ring
  have htime : star y * weakChiRawTime B n i +
      h ^ 2 * k * B (n + 1) i = weakChiFrameTime B n i := by
    rw [hcoef]
    simpa only [y, weakChiRawTime, weakChiFrameTime] using ht
  have hf := weak_chi_force_in_frame R hR (n + 1)
    (A (n + 1)) (B (n + 1)) i
  have hforce : star y * weakChiNativeForce R A B (n + 1) i =
      -k * B (n + 1) i + source := by
    rw [show -k * B (n + 1) i + source =
      -(((q + calibrationWell (f ^ 2) : ℝ) : ℂ)) *
        B (n + 1) i + ((Real.sqrt q : ℂ) / 361) * E + spring by
      dsimp [source, δ, k]
      push_cast
      ring]
    exact hf
  have hres := generic_carrier_residual y h k
    (weakChiRawTime B n i) (B (n + 1) i)
    (weakChiNativeForce R A B (n + 1) i)
    (weakChiFrameTime B n i) source htime hforce
  have hh : h ^ 2 = (((1 / 19 : ℝ) ^ 2 : ℝ) : ℂ) := by
    dsimp [h]
    push_cast
    ring
  rw [← hh]
  change weakChiFrameTime B n i + h ^ 2 * δ * B (n + 1) i -
      h ^ 2 * ((Real.sqrt q : ℂ) / 361) * E - h ^ 2 * spring =
    star y * (weakChiRawTime B n i -
      h ^ 2 * weakChiNativeForce R A B (n + 1) i)
  calc
    _ = weakChiFrameTime B n i - h ^ 2 * source := by
      dsimp [source]
      ring
    _ = _ := hres

end
end LeanHamiltonJacobi
