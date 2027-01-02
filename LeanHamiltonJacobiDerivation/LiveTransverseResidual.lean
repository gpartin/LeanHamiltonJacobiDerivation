import LeanHamiltonJacobiDerivation.AlignedTransverseChannels
import LeanHamiltonJacobiDerivation.VariableStencilResidual

/-!
# Exact variable-background correction for the reciprocal area channel

These identities retain the two occupied fields and their spatial variation.
They do not assume a single local phase or replace the exact rotating history
by the frozen modal matrix.
-/

namespace LeanHamiltonJacobi

open Stage1Native C19Core.CoarseGraining

noncomputable section

private theorem spectral_eq_laplacian (g : C19Lattice Site)
    (u : Site → ℂ) (i : Site) :
    spectralRulerForce g u i = -2 * scalarC19Laplacian g u i := by
  simp only [spectralRulerForce, scalarC19Laplacian, Complex.real_smul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Exact product correction for the same doubled C19 stencil that enters
the full Ψ–χ transverse force. -/
theorem live_spectral_product_residual (g : C19Lattice Site)
    (c u : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => c j * u j) i =
      c i * spectralRulerForce g u i -
        2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
          (c i - c (g.neighbor i d)) * u (g.neighbor i d) := by
  rw [spectral_eq_laplacian g (fun j => c j * u j) i,
    variable_c19_product_residual,
    spectral_eq_laplacian g u i]
  ring

/-- The area channel contains two independent coefficient residuals, one
for Ψ and one for χ. Both arise from the unchanged native action. -/
theorem live_transverse_area_residual (g : C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => p j * b j - c j * a j) i =
      p i * spectralRulerForce g b i -
      c i * spectralRulerForce g a i -
      2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (p i - p (g.neighbor i d)) * b (g.neighbor i d) +
      2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (c i - c (g.neighbor i d)) * a (g.neighbor i d) := by
  have hsub : spectralRulerForce g (fun j => p j * b j - c j * a j) i =
      spectralRulerForce g (fun j => p j * b j) i -
      spectralRulerForce g (fun j => c j * a j) i := by
    simp only [spectralRulerForce, Complex.real_smul, Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsub, live_spectral_product_residual g p b i,
    live_spectral_product_residual g c a i]
  ring

end
end LeanHamiltonJacobi
