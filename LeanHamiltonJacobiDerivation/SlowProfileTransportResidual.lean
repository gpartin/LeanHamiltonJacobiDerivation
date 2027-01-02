import LeanHamiltonJacobiDerivation.LiveForceTangent
import LeanHamiltonJacobiDerivation.VariableStencilResidual
import LeanHamiltonJacobiDerivation.OccupiedSlowFamily

/-!
# Native transport correction on the exact slow occupied profile

This bounds the spatial coefficient error for a transported scalar product.
It is one term of the coupled eikonal residual, not the full WKB theorem.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

theorem slow_profile_product_residual (R U : ℝ) (hR : 1 ≤ R) (hU : 0 ≤ U)
    (u : Site → ℂ) (i : Site)
    (hu : ∀ d : C19Neighbor,
      ‖u (infiniteGeometry.neighbor i d)‖ ≤ U) :
    ‖scalarC19Laplacian infiniteGeometry
        (fun j => (slowCosineProfile R j : ℂ) * u j) i -
      (slowCosineProfile R i : ℂ) *
        scalarC19Laplacian infiniteGeometry u i‖ ≤ (6 / R) * U := by
  have hRpos : 0 < R := by linarith
  have hδ : 0 ≤ 1 / (4 * R) := by positivity
  have hc (d : C19Neighbor) :
      ‖(slowCosineProfile R i : ℂ) -
        (slowCosineProfile R (infiniteGeometry.neighbor i d) : ℂ)‖ ≤
          1 / (4 * R) := by
    have he : (slowCosineProfile R i : ℂ) -
        (slowCosineProfile R (infiniteGeometry.neighbor i d) : ℂ) =
        ((slowCosineProfile R i -
          slowCosineProfile R (infiniteGeometry.neighbor i d) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [he, Complex.norm_real]
    exact slow_cosine_neighbor_bound R hR i d
  have hb := variable_c19_residual_bound infiniteGeometry
    (fun j => (slowCosineProfile R j : ℂ)) u i (1 / (4 * R)) U hδ hU hc hu
  convert hb using 1
  field_simp
  ring

end
end LeanHamiltonJacobi
