import LeanHamiltonJacobiDerivation.SlowPopulationLinks

/-!
# Reciprocal area residual on the exact occupied slow family

Both background coefficients are the actual rotating Ψ and χ components of
the exact V3.7 history. The perturbation amplitude bounds are explicit
hypotheses; this theorem does not assume an inserted optical potential.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

def slowCosineMatterCarrier (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.clockAmplitude
    (supportedPopulation 100 (slowCosineProfile R) i) (1 / 19)
    (slowCosineProfile R i ^ 2 +
      supportedPopulation 100 (slowCosineProfile R) i) n

/-- The native area-channel correction is controlled for both freely
rotating occupied coefficients at a stated native tick. The `n/R` factor
is retained rather than silently frozen away. -/
theorem slow_cosine_live_area_residual_bound
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (i : Site)
    (a b : Site → ℂ) (Ua Ub : ℝ)
    (hUa : 0 ≤ Ua) (hUb : 0 ≤ Ub)
    (ha : ∀ d : LeanDirac.C19Neighbor,
      ‖a (asDiracGeometry.neighbor i d)‖ ≤ Ua)
    (hb : ∀ d : LeanDirac.C19Neighbor,
      ‖b (asDiracGeometry.neighbor i d)‖ ≤ Ub) :
    ‖spectralRulerForce asDiracGeometry
        (fun j => slowCosineMatterCarrier R n j * b j -
          slowCosineChiCarrier R n j * a j) i -
      (slowCosineMatterCarrier R n i *
          spectralRulerForce asDiracGeometry b i -
        slowCosineChiCarrier R n i *
          spectralRulerForce asDiracGeometry a i)‖ ≤
      48 * (((275 * (n : ℝ) + 3) / R) * Ub +
        (1 / (4 * R)) * Ua) := by
  have hRpos : 0 < R := by linarith
  have hδp : 0 ≤ (275 * (n : ℝ) + 3) / R := by positivity
  have hδc : 0 ≤ 1 / (4 * R) := by positivity
  have hp (d : LeanDirac.C19Neighbor) :
      ‖slowCosineMatterCarrier R n i -
        slowCosineMatterCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
          (275 * (n : ℝ) + 3) / R := by
    simpa only [slowCosineMatterCarrier, asDiracGeometry] using
      slow_cosine_live_matter_neighbor_bound R hR n i d
  have hc (d : LeanDirac.C19Neighbor) :
      ‖slowCosineChiCarrier R n i -
        slowCosineChiCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
          1 / (4 * R) :=
    slow_cosine_live_chi_neighbor_bound R hR n i d
  exact live_transverse_area_residual_bound asDiracGeometry
    (slowCosineMatterCarrier R n) (slowCosineChiCarrier R n) a b i
    ((275 * (n : ℝ) + 3) / R) (1 / (4 * R)) Ua Ub
    hδp hδc hUa hUb hp hc ha hb

end
end LeanHamiltonJacobi
