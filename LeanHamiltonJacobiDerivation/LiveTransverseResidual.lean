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

private theorem spectral_sub (g : LeanDirac.C19Lattice Site)
    (u v : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => u j - v j) i =
      spectralRulerForce g u i - spectralRulerForce g v i := by
  simp only [spectralRulerForce, Complex.real_smul]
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
  rw [spectral_sub, live_spectral_product_residual g p b i,
    live_spectral_product_residual g c a i]
  ring

/-- The doubled native stencil has total neighbor weight 48. This bounds
one exact variable-coefficient correction without freezing the background. -/
theorem live_spectral_product_residual_bound (g : LeanDirac.C19Lattice Site)
    (c u : Site → ℂ) (i : Site) (δ U : ℝ)
    (hδ : 0 ≤ δ) (_hU : 0 ≤ U)
    (hc : ∀ d : LeanDirac.C19Neighbor,
      ‖c i - c (g.neighbor i d)‖ ≤ δ)
    (hu : ∀ d : LeanDirac.C19Neighbor,
      ‖u (g.neighbor i d)‖ ≤ U) :
    ‖spectralRulerForce g (fun j => c j * u j) i -
      c i * spectralRulerForce g u i‖ ≤ 48 * δ * U := by
  have heq : spectralRulerForce g (fun j => c j * u j) i -
      c i * spectralRulerForce g u i =
      -(∑ d : LeanDirac.C19Neighbor,
        ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
          (c i - c (g.neighbor i d)) * u (g.neighbor i d)) := by
    rw [live_spectral_product_residual]
    ring
  rw [heq, norm_neg]
  calc
    ‖∑ d : LeanDirac.C19Neighbor,
        ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
          (c i - c (g.neighbor i d)) * u (g.neighbor i d)‖ ≤
      ∑ d : LeanDirac.C19Neighbor,
        ‖((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
          (c i - c (g.neighbor i d)) * u (g.neighbor i d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d : LeanDirac.C19Neighbor,
        (2 * LeanDirac.c19Weight d) * δ * U := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      have hw : 0 ≤ LeanDirac.c19Weight d := by
        unfold LeanDirac.c19Weight
        split <;> norm_num
      have h2w : 0 ≤ 2 * LeanDirac.c19Weight d := by nlinarith [hw]
      rw [show ‖((2 * LeanDirac.c19Weight d : ℝ) : ℂ)‖ =
          2 * LeanDirac.c19Weight d by
        simpa only [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg h2w]]
      gcongr
      · exact hc d
      · exact hu d
    _ = 48 * δ * U := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hs : (∑ d : LeanDirac.C19Neighbor,
          2 * LeanDirac.c19Weight d) = (48 : ℝ) := by
        norm_num [LeanDirac.c19Weight, Fin.sum_univ_succ]
      rw [hs]

/-- Both live background coefficients enter the exact area-channel error.
The bound is uniform over any C19 geometry satisfying the given link and
perturbation-amplitude estimates. -/
theorem live_transverse_area_residual_bound (g : LeanDirac.C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site)
    (δp δc Ua Ub : ℝ)
    (hδp : 0 ≤ δp) (hδc : 0 ≤ δc)
    (hUa : 0 ≤ Ua) (hUb : 0 ≤ Ub)
    (hp : ∀ d : LeanDirac.C19Neighbor,
      ‖p i - p (g.neighbor i d)‖ ≤ δp)
    (hc : ∀ d : LeanDirac.C19Neighbor,
      ‖c i - c (g.neighbor i d)‖ ≤ δc)
    (ha : ∀ d : LeanDirac.C19Neighbor,
      ‖a (g.neighbor i d)‖ ≤ Ua)
    (hb : ∀ d : LeanDirac.C19Neighbor,
      ‖b (g.neighbor i d)‖ ≤ Ub) :
    ‖spectralRulerForce g (fun j => p j * b j - c j * a j) i -
      (p i * spectralRulerForce g b i -
        c i * spectralRulerForce g a i)‖ ≤
        48 * (δp * Ub + δc * Ua) := by
  have heq : spectralRulerForce g (fun j => p j * b j - c j * a j) i -
      (p i * spectralRulerForce g b i -
        c i * spectralRulerForce g a i) =
      (spectralRulerForce g (fun j => p j * b j) i -
        p i * spectralRulerForce g b i) -
      (spectralRulerForce g (fun j => c j * a j) i -
        c i * spectralRulerForce g a i) := by
    rw [spectral_sub]
    ring
  rw [heq]
  calc
    _ ≤ ‖spectralRulerForce g (fun j => p j * b j) i -
          p i * spectralRulerForce g b i‖ +
        ‖spectralRulerForce g (fun j => c j * a j) i -
          c i * spectralRulerForce g a i‖ := norm_sub_le _ _
    _ ≤ 48 * δp * Ub + 48 * δc * Ua :=
      add_le_add
        (live_spectral_product_residual_bound g p b i δp Ub hδp hUb hp hb)
        (live_spectral_product_residual_bound g c a i δc Ua hδc hUa hc ha)
    _ = 48 * (δp * Ub + δc * Ua) := by ring

end
end LeanHamiltonJacobi
