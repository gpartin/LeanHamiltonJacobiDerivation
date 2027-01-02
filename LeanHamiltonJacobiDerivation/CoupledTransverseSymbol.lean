import LeanHamiltonJacobiDerivation.AlignedTransverseChannels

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

end
end LeanHamiltonJacobi
