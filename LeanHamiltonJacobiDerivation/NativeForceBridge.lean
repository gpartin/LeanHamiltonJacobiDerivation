import LeanHamiltonJacobiDerivation.OccupiedFullTangent

/-!
# Bridge between the two canonical C19 representations

The gravity and Dirac libraries encode the same field components in distinct
Lean structures. We first compare their weighted local difference operators.
The complete vector-force identity is the next handoff; a scalar stencil
identity alone does not establish it.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

theorem native_weight_agrees (d : C19Neighbor) :
    LeanDirac.c19Weight d = LeanEinstein.V37Substrate.c19Weight d := by
  rfl

theorem native_wedge_agrees (a b : Fin 3 → ℂ) :
    LeanDirac.wedge a b = LeanEinstein.V37Substrate.wedge a b := by
  funext k
  fin_cases k <;> rfl

/-- Both native C19 encodings give the same scalar difference at a site.
The factor two belongs to the directed-bond force convention. -/
theorem doubled_stencil_is_negative_laplacian (f : Site → ℂ) (i : Site) :
    (∑ d : C19Neighbor,
      (2 * LeanDirac.c19Weight d : ℝ) •
        (f (asDiracGeometry.neighbor i d) - f i)) =
      (-2 : ℂ) * scalarC19Laplacian infiniteGeometry f i := by
  unfold scalarC19Laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [asDiracGeometry, Complex.real_smul]
  rw [native_weight_agrees]
  push_cast
  ring

end
end LeanHamiltonJacobi
