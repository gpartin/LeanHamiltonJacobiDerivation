import LeanHamiltonJacobiDerivation.AlignedTransverseChannels
import LeanHamiltonJacobiDerivation.OccupiedSlowFamily

/-!
# Action-derived frozen two-channel transverse symbol

This is the exact mode matrix of the full two-field tangent on a uniform
aligned occupied state. It is a local comparison for the slow family, not
yet a stability or eikonal theorem on that varying exact history.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

private theorem spectral_const_mul (g : LeanDirac.C19Lattice Site)
    (z : ℂ) (u : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => z * u j) i =
      z * spectralRulerForce g u i := by
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Exact first row of the reciprocal native force matrix on a C19
eigenmode. The spatial cross coefficient is fixed by the action. -/
theorem aligned_matter_mode_symbol (g : LeanDirac.C19Lattice Site)
    (p c L : ℝ) (α β : ℂ) (u : Site → ℂ) (i : Site)
    (hu : spectralRulerForce g u i = -(L : ℂ) * u i) :
    (LeanWeakForce.fullForceTangent g
      (alignedLayer (fun _ => (p : ℂ)) (fun _ => (c : ℂ)))
      (alignedTransverseDirection (fun j => α * u j) (fun j => β * u j)) i).1 0 =
      -(((p ^ 2 + c ^ 2 + c ^ 2 * L / 361 : ℝ) : ℂ) * α -
        ((p * c * L / 361 : ℝ) : ℂ) * β) * u i := by
  rw [aligned_transverse_matter_force]
  have hz : (fun j => (p : ℂ) * (β * u j) - (c : ℂ) * (α * u j)) =
      (fun j => ((p : ℂ) * β - (c : ℂ) * α) * u j) := by
    funext j
    ring
  rw [hz, spectral_const_mul, hu]
  simp [Complex.normSq_ofReal]
  push_cast
  ring

/-- Exact second row includes the independent direct χ spring. -/
theorem aligned_regulator_mode_symbol (g : LeanDirac.C19Lattice Site)
    (p c L : ℝ) (α β : ℂ) (u : Site → ℂ) (i : Site)
    (hu : spectralRulerForce g u i = -(L : ℂ) * u i) :
    (LeanWeakForce.fullForceTangent g
      (alignedLayer (fun _ => (p : ℂ)) (fun _ => (c : ℂ)))
      (alignedTransverseDirection (fun j => α * u j) (fun j => β * u j)) i).2 0 =
      -(((p ^ 2 + calibrationWell (c ^ 2) +
          (1 + p ^ 2 / 361) * L : ℝ) : ℂ) * β -
        ((p * c * L / 361 : ℝ) : ℂ) * α) * u i := by
  rw [aligned_transverse_regulator_force]
  have hz : (fun j => (p : ℂ) * (β * u j) - (c : ℂ) * (α * u j)) =
      (fun j => ((p : ℂ) * β - (c : ℂ) * α) * u j) := by
    funext j
    ring
  rw [hz, spectral_const_mul, hu]
  have hb : spectralRulerForce g (fun j => β * u j) i =
      β * spectralRulerForce g u i := spectral_const_mul g β u i
  rw [hb, hu]
  simp [Complex.normSq_ofReal]
  push_cast
  ring

/-- The action-derived frozen transverse diagonal rates stay separated on
the occupied slow-profile band at resolved long wavelength. The bounds on
`x` and `q` are the χ density and matter occupation ranges of that family;
this algebraic result does not assert stability of its rotating history. -/
theorem frozen_transverse_diagonal_gap (x q W L : ℝ)
    (hxlo : 324 ≤ x) (hxhi : x ≤ 361)
    (hqlo : 0 ≤ q) (hqhi : q ≤ 104) (hW : W ≤ 0)
    (hLlo : 0 ≤ L) (hLhi : L ≤ 1) :
    323 < (x + q + x * L / 361) -
      (q + W + (1 + q / 361) * L) := by
  have ha : x - 361 - q ≤ 0 := by linarith
  have hab : -141 ≤ x - 361 - q := by linarith
  have hb : L - 1 ≤ 0 := by linarith
  have hprod : 0 ≤ (x - 361 - q) * (L - 1) :=
    mul_nonneg_of_nonpos_of_nonpos ha hb
  nlinarith

/-- The conditional algebraic gap applies to the actual action-balanced
occupied cosine family at every site and every resolved symbol `0 ≤ L ≤ 1`.
This remains a frozen-coefficient statement, not a live phase theorem. -/
theorem slow_cosine_frozen_diagonal_gap (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (L : ℝ) (hLlo : 0 ≤ L) (hLhi : L ≤ 1) :
    323 <
      (slowCosineProfile R i ^ 2 +
        supportedPopulation 100 (slowCosineProfile R) i +
        slowCosineProfile R i ^ 2 * L / 361) -
      (supportedPopulation 100 (slowCosineProfile R) i +
        calibrationWell (slowCosineProfile R i ^ 2) +
        (1 + supportedPopulation 100 (slowCosineProfile R) i / 361) * L) := by
  obtain ⟨hflo, hfhi⟩ := slow_cosine_band R i
  obtain ⟨hplo, hphi⟩ := supported_population_bounds
    (slowCosineProfile R) (slow_cosine_band R)
    (slow_cosine_radial_bound R hR) i
  have hx : slowCosineProfile R i ^ 2 - 361 ≤ 0 := by nlinarith
  have hx4 : 0 ≤ (slowCosineProfile R i ^ 2 - 361) ^ 4 := by positivity
  have hx5 : (slowCosineProfile R i ^ 2 - 361) ^ 5 ≤ 0 := by
    calc
      _ = (slowCosineProfile R i ^ 2 - 361) *
          (slowCosineProfile R i ^ 2 - 361) ^ 4 := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hx4
  have hw : calibrationWell (slowCosineProfile R i ^ 2) ≤ 0 := by
    unfold calibrationWell
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx5]) (by norm_num)
  exact frozen_transverse_diagonal_gap _ _ _ L
    (by nlinarith) (by nlinarith) (by linarith) hphi hw hLlo hLhi

end
end LeanHamiltonJacobi
