import LeanHamiltonJacobiDerivation.OccupiedFullTangent

/-!
# Exact C19 product residual for a varying native coefficient

The transported product does not equal a pointwise frozen coefficient times
the matter stencil. The remainder below is the full set of C19 neighbor
differences. It is an algebraic input to a future quantitative phase bound,
not a WKB or Hamilton--Jacobi conclusion.
-/

namespace LeanHamiltonJacobi

open Stage1Native

noncomputable section

theorem variable_c19_product_residual (g : C19Lattice Site)
    (c u : Site → ℂ) (i : Site) :
    scalarC19Laplacian g (fun j => c j * u j) i =
      c i * scalarC19Laplacian g u i +
      ∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (c i - c (g.neighbor i d)) * u (g.neighbor i d) := by
  unfold scalarC19Laplacian
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The omitted variable-coefficient term is uniformly small when the actual
C19 links vary slowly. The constant 24 is the sum of the native face and edge
weights, not a fitted continuum coefficient. -/
theorem variable_c19_residual_bound (g : C19Lattice Site)
    (c u : Site → ℂ) (i : Site) (δ U : ℝ)
    (hδ : 0 ≤ δ) (_hU : 0 ≤ U)
    (hc : ∀ d : C19Neighbor,
      ‖c i - c (g.neighbor i d)‖ ≤ δ)
    (hu : ∀ d : C19Neighbor,
      ‖u (g.neighbor i d)‖ ≤ U) :
    ‖scalarC19Laplacian g (fun j => c j * u j) i -
      c i * scalarC19Laplacian g u i‖ ≤ 24 * δ * U := by
  rw [variable_c19_product_residual, add_sub_cancel_left]
  calc
    ‖∑ d : C19Neighbor, (c19Weight d : ℂ) *
        (c i - c (g.neighbor i d)) * u (g.neighbor i d)‖ ≤
      ∑ d : C19Neighbor, ‖(c19Weight d : ℂ) *
        (c i - c (g.neighbor i d)) * u (g.neighbor i d)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d : C19Neighbor, c19Weight d * δ * U := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      have hw : 0 ≤ c19Weight d := by
        unfold c19Weight
        split <;> norm_num
      rw [show ‖(c19Weight d : ℂ)‖ = c19Weight d by
        simp [Complex.norm_real, abs_of_nonneg hw]]
      gcongr
      · exact hc d
      · exact hu d
    _ = 24 * δ * U := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hs : (∑ d : C19Neighbor, c19Weight d) = (24 : ℝ) := by
        norm_num [Stage1Native.c19Weight, Fin.sum_univ_succ]
      rw [hs]

end
end LeanHamiltonJacobi
