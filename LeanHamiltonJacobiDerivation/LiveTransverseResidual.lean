import LeanHamiltonJacobiDerivation.AlignedTransverseChannels

/-!
# Exact variable-background correction for the reciprocal area channel

The force theorem uses LeanDirac's C19 representation, already connected to
the native action by `native_force_bridge`. This module works directly with
that representation; the older Stage1Native scalar lattice has a distinct
type and cannot be silently substituted for it.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

/-- Exact product correction for the doubled C19 stencil that enters
the full Ψ–χ transverse force. -/
theorem live_spectral_product_residual (g : LeanDirac.C19Lattice Site)
    (c u : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => c j * u j) i =
      c i * spectralRulerForce g u i -
        ∑ d : LeanDirac.C19Neighbor,
          ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
            (c i - c (g.neighbor i d)) * u (g.neighbor i d) := by
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The area channel contains two independent coefficient residuals, one
for Ψ and one for χ. Both arise from the unchanged native action. -/
theorem live_transverse_area_residual (g : LeanDirac.C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => p j * b j - c j * a j) i =
      p i * spectralRulerForce g b i -
      c i * spectralRulerForce g a i -
      ∑ d : LeanDirac.C19Neighbor,
        ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
          (p i - p (g.neighbor i d)) * b (g.neighbor i d) +
      ∑ d : LeanDirac.C19Neighbor,
        ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
          (c i - c (g.neighbor i d)) * a (g.neighbor i d) := by
  have hsub : spectralRulerForce g (fun j => p j * b j - c j * a j) i =
      spectralRulerForce g (fun j => p j * b j) i -
      spectralRulerForce g (fun j => c j * a j) i := by
    simp only [spectralRulerForce, Complex.real_smul]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsub, live_spectral_product_residual g p b i,
    live_spectral_product_residual g c a i]
  ring

end
end LeanHamiltonJacobi
