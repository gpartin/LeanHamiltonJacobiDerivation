import LeanHamiltonJacobiDerivation.OccupiedFullTangent

/-!
# Bridge between the two canonical C19 representations

The gravity and Dirac libraries encode the same field components in distinct
Lean structures. We first compare their weighted local difference operators.
The complete vector-force identity is established componentwise below.
This connects the two source encodings without changing their native action.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

theorem native_weight_agrees (d : C19Neighbor) :
    LeanDirac.c19Weight d = LeanEinstein.V37Substrate.c19Weight d := by
  rfl

theorem native_wedge_agrees (a b : Fin 3 → ℂ) :
    LeanDirac.wedge a b = LeanEinstein.V37Substrate.wedge a b := by
  funext k
  fin_cases k <;> rfl

theorem native_density_agrees (a : Fin 3 → ℂ) :
    LeanDirac.density a = LeanEinstein.V37Substrate.density a := by
  rfl

theorem native_adjoint_agrees (a b : Fin 3 → ℂ) :
    C19Core.CoarseGraining.wedgeAdjoint a b =
      LeanEinstein.Stage1.InfiniteDynamics.adj a b := by
  funext k
  fin_cases k <;>
    simp [C19Core.CoarseGraining.wedgeAdjoint,
      LeanEinstein.Stage1.InfiniteDynamics.adj]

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

theorem native_vector_stencil_matter_component (v : VectorLayer Site)
    (i : Site) (k : Fin 3) :
    (vectorStencil asDiracGeometry v i).1 k =
      ∑ d : C19Neighbor,
        (2 * LeanDirac.c19Weight d : ℝ) •
          ((v (asDiracGeometry.neighbor i d)).1 k - (v i).1 k) := by
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.fst ℝ LeanDirac.C3 LeanDirac.C3)
  change eval (vectorStencil asDiracGeometry v i) = _
  simp [vectorStencil, map_sum, eval, Complex.real_smul]

theorem native_vector_stencil_regulator_component (v : VectorLayer Site)
    (i : Site) (k : Fin 3) :
    (vectorStencil asDiracGeometry v i).2 k =
      ∑ d : C19Neighbor,
        (2 * LeanDirac.c19Weight d : ℝ) •
          ((v (asDiracGeometry.neighbor i d)).2 k - (v i).2 k) := by
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.snd ℝ LeanDirac.C3 LeanDirac.C3)
  change eval (vectorStencil asDiracGeometry v i) = _
  simp [vectorStencil, map_sum, eval, Complex.real_smul]

theorem native_area_stencil_bridge (q : LeanEinstein.V37Substrate.State Site)
    (i : Site) (k : Fin 3) :
    (vectorStencil asDiracGeometry
      (channels ∘ vectorLayer (asDiracLayer q)) i).1 k =
      (-2 : ℂ) * LeanEinstein.Stage1.InfiniteDynamics.areaLap q i k := by
  rw [native_vector_stencil_matter_component]
  have h := doubled_stencil_is_negative_laplacian
    (fun j => LeanEinstein.V37Substrate.wedge (q.chi j) (q.psi j) k) i
  simpa [channels, vectorLayer, asDiracLayer, atSite,
    native_wedge_agrees, LeanEinstein.Stage1.InfiniteDynamics.areaLap,
    LeanEinstein.Stage1.InfiniteDynamics.lap,
    LeanEinstein.Stage1.InfiniteDynamics.W] using h

theorem native_regulator_stencil_bridge (q : LeanEinstein.V37Substrate.State Site)
    (i : Site) (k : Fin 3) :
    (vectorStencil asDiracGeometry
      (channels ∘ vectorLayer (asDiracLayer q)) i).2 k =
      (-2 : ℂ) * LeanEinstein.Stage1.InfiniteDynamics.lap q.chi i k := by
  rw [native_vector_stencil_regulator_component]
  have h := doubled_stencil_is_negative_laplacian
    (fun j => q.chi j k) i
  simpa [channels, vectorLayer, asDiracLayer, atSite,
    LeanEinstein.Stage1.InfiniteDynamics.lap] using h

theorem native_channel_stencil_pair (q : LeanEinstein.V37Substrate.State Site)
    (i : Site) :
    vectorStencil asDiracGeometry
      (channels ∘ vectorLayer (asDiracLayer q)) i =
      ((fun k => (-2 : ℂ) *
        LeanEinstein.Stage1.InfiniteDynamics.areaLap q i k),
       (fun k => (-2 : ℂ) *
        LeanEinstein.Stage1.InfiniteDynamics.lap q.chi i k)) := by
  apply Prod.ext
  · funext k
    exact native_area_stencil_bridge q i k
  · funext k
    exact native_regulator_stencil_bridge q i k

/-- The matter force produced by the Dirac encoding agrees componentwise
with minus the incident-energy gradient on the same infinite C19 data. -/
theorem native_matter_force_bridge (q : LeanEinstein.V37Substrate.State Site)
    (i : Site) (k : Fin 3) :
    (vectorForce asDiracGeometry (vectorLayer (asDiracLayer q)) i).1 k =
      -(LeanEinstein.Stage1.InfiniteDynamics.gradP q i k) := by
  unfold vectorForce
  rw [native_channel_stencil_pair]
  fin_cases k <;> simp [vectorForce, localForce, transportResponse, vectorLayer,
    asDiracLayer, atSite, stateOfLayer, onsiteGradient,
    LeanEinstein.Stage1.InfiniteDynamics.gradP,
    LeanEinstein.Stage1.InfiniteDynamics.matterGradient,
    LeanEinstein.Stage1.InfiniteDynamics.adj,
    C19Core.CoarseGraining.wedgeAdjoint,
    LeanDirac.density, LeanEinstein.V37Substrate.density,
    LeanDirac.c3ScaleReal, Stage1Native.c3ScaleReal,
    Stage1Native.c3Add, Complex.real_smul] <;> ring

/-- The reciprocal χ force agrees as well, including the sixth-power well,
the transported exterior area, and the direct C19 spring. -/
theorem native_regulator_force_bridge (q : LeanEinstein.V37Substrate.State Site)
    (i : Site) (k : Fin 3) :
    (vectorForce asDiracGeometry (vectorLayer (asDiracLayer q)) i).2 k =
      -(LeanEinstein.Stage1.InfiniteDynamics.gradC q i k) := by
  unfold vectorForce
  rw [native_channel_stencil_pair]
  fin_cases k <;> simp [localForce, transportResponse, vectorLayer,
    asDiracLayer, atSite, stateOfLayer, onsiteGradient,
    LeanEinstein.Stage1.InfiniteDynamics.gradC,
    LeanEinstein.Stage1.InfiniteDynamics.regulatorGradient,
    LeanEinstein.Stage1.InfiniteDynamics.adj,
    C19Core.CoarseGraining.wedgeAdjoint,
    LeanDirac.density, LeanEinstein.V37Substrate.density,
    LeanDirac.c3ScaleReal, Stage1Native.c3ScaleReal,
    Stage1Native.c3Add, Complex.real_smul] <;> ring

theorem native_force_bridge (q : LeanEinstein.V37Substrate.State Site)
    (i : Site) :
    vectorForce asDiracGeometry (vectorLayer (asDiracLayer q)) i =
      (-(LeanEinstein.Stage1.InfiniteDynamics.gradP q i),
       -(LeanEinstein.Stage1.InfiniteDynamics.gradC q i)) := by
  apply Prod.ext
  · funext k
    exact native_matter_force_bridge q i k
  · funext k
    exact native_regulator_force_bridge q i k

end
end LeanHamiltonJacobi
