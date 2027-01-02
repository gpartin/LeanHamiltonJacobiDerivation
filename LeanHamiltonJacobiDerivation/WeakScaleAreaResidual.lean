import LeanHamiltonJacobiDerivation.WeakScaleCarrier

/-!
# Reciprocal spatial area residual on a weak occupied history

Both coefficients are actual freely rotating fields of the exact prepared
V3.7 history. The theorem bounds only the C19 area-channel correction;
the complete centered two-field phase residual and stability are separate.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

theorem weak_cosine_live_area_residual_bound
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (i : Site)
    (a b : Site → ℂ) (Ua Ub : ℝ)
    (hUa : 0 ≤ Ua) (hUb : 0 ≤ Ub)
    (ha : ∀ d : LeanDirac.C19Neighbor,
      ‖a (asDiracGeometry.neighbor i d)‖ ≤ Ua)
    (hb : ∀ d : LeanDirac.C19Neighbor,
      ‖b (asDiracGeometry.neighbor i d)‖ ≤ Ub) :
    ‖spectralRulerForce asDiracGeometry
        (fun j => weakCosineMatterCarrier R n j * b j -
          weakCosineChiCarrier R n j * a j) i -
      (weakCosineMatterCarrier R n i *
          spectralRulerForce asDiracGeometry b i -
        weakCosineChiCarrier R n i *
          spectralRulerForce asDiracGeometry a i)‖ ≤
      48 * (((275 * (n : ℝ) + 3) / R ^ 3) * Ub +
        (1 / (4 * R ^ 3)) * Ua) := by
  have hRpos : 0 < R := by linarith
  have hδp : 0 ≤ (275 * (n : ℝ) + 3) / R ^ 3 := by positivity
  have hδc : 0 ≤ 1 / (4 * R ^ 3) := by positivity
  have hp (d : LeanDirac.C19Neighbor) :
      ‖weakCosineMatterCarrier R n i -
        weakCosineMatterCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
          (275 * (n : ℝ) + 3) / R ^ 3 := by
    simpa only [asDiracGeometry] using
      weak_cosine_live_matter_neighbor_bound R hR n i d
  have hc (d : LeanDirac.C19Neighbor) :
      ‖weakCosineChiCarrier R n i -
        weakCosineChiCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
          1 / (4 * R ^ 3) :=
    weak_cosine_live_chi_neighbor_bound R hR n i d
  exact live_transverse_area_residual_bound asDiracGeometry
    (weakCosineMatterCarrier R n) (weakCosineChiCarrier R n) a b i
    ((275 * (n : ℝ) + 3) / R ^ 3) (1 / (4 * R ^ 3)) Ua Ub
    hδp hδc hUa hUb hp hc ha hb

/-- The live reciprocal area correction vanishes at inverse scale
through the specified slow-time interval, provided the perturbation
amplitudes stay bounded independently. -/
theorem weak_cosine_live_area_residual_slow_time
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (hn : (n : ℝ) ≤ R ^ 2)
    (i : Site) (a b : Site → ℂ) (Ua Ub : ℝ)
    (hUa : 0 ≤ Ua) (hUb : 0 ≤ Ub)
    (ha : ∀ d : LeanDirac.C19Neighbor,
      ‖a (asDiracGeometry.neighbor i d)‖ ≤ Ua)
    (hb : ∀ d : LeanDirac.C19Neighbor,
      ‖b (asDiracGeometry.neighbor i d)‖ ≤ Ub) :
    ‖spectralRulerForce asDiracGeometry
        (fun j => weakCosineMatterCarrier R n j * b j -
          weakCosineChiCarrier R n j * a j) i -
      (weakCosineMatterCarrier R n i *
          spectralRulerForce asDiracGeometry b i -
        weakCosineChiCarrier R n i *
          spectralRulerForce asDiracGeometry a i)‖ ≤
      48 * ((278 / R) * Ub + (1 / (4 * R ^ 3)) * Ua) := by
  have hRpos : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hR3ge : R ≤ R ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR2) hRpos.le]
  have h3 : 3 / R ^ 3 ≤ 3 / R := by
    apply (div_le_div_iff₀ (pow_pos hRpos 3) hRpos).2
    linarith
  have hδ : (275 * (n : ℝ) + 3) / R ^ 3 ≤ 278 / R := by
    calc
      _ ≤ (275 * R ^ 2 + 3) / R ^ 3 :=
        div_le_div_of_nonneg_right (by linarith [hn]) (by positivity)
      _ = 275 / R + 3 / R ^ 3 := by
        field_simp [ne_of_gt hRpos]
        <;> ring
      _ ≤ 275 / R + 3 / R := add_le_add_right h3 _
      _ = 278 / R := by ring
  have hbase := weak_cosine_live_area_residual_bound R hR n i a b
    Ua Ub hUa hUb ha hb
  exact hbase.trans (by gcongr)

end
end LeanHamiltonJacobi
