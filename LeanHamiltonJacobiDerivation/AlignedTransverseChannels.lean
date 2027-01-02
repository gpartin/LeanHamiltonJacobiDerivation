import LeanHamiltonJacobiDerivation.LiveForceTangent

/-!
# Full two-field transverse channel on the aligned occupied background

The exact slow family has aligned Ψ and χ. Its transported exterior-area
channel vanishes on the background but has a nonzero first variation.
These identities are preparatory for the coupled principal symbol.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

def alignedLayer (p c : Site → ℂ) : VectorLayer Site :=
  fun i => (![0, 0, p i], ![0, 0, c i])

def alignedTransverseDirection (a b : Site → ℂ) : VectorLayer Site :=
  fun i => (![a i, 0, 0], ![b i, 0, 0])

theorem aligned_area_zero (p c : Site → ℂ) (i : Site) :
    (channels (alignedLayer p c i)).1 = 0 := by
  funext k
  fin_cases k <;>
    simp [channels, alignedLayer, LeanDirac.wedge]

/-- The first-order exterior area is a coupled combination of both
perturbations. The sign follows the native oriented-cube wedge. -/
theorem aligned_transverse_channel (p c a b : Site → ℂ) (i : Site) :
    (LeanWeakForce.fullChannelTangent
      (alignedLayer p c) (alignedTransverseDirection a b) i).1 =
      ![0, p i * b i - c i * a i, 0] := by
  funext k
  fin_cases k <;>
    simp [LeanWeakForce.fullChannelTangent, alignedLayer,
      alignedTransverseDirection, LeanDirac.wedgeFirstVariation,
      LeanDirac.wedge, LeanDirac.c3Add, stateOfLayer] <;> ring

theorem aligned_transverse_spring_channel (p c a b : Site → ℂ) (i : Site) :
    (LeanWeakForce.fullChannelTangent
      (alignedLayer p c) (alignedTransverseDirection a b) i).2 =
      ![b i, 0, 0] := by
  rfl

theorem aligned_transverse_channels (p c a b : Site → ℂ) :
    LeanWeakForce.fullChannelTangent
      (alignedLayer p c) (alignedTransverseDirection a b) =
      (fun i => (![0, p i * b i - c i * a i, 0], ![b i, 0, 0])) := by
  funext i
  apply Prod.ext
  · exact aligned_transverse_channel p c a b i
  · exact aligned_transverse_spring_channel p c a b i

theorem aligned_background_area_stencil_zero (g : LeanDirac.C19Lattice Site)
    (p c : Site → ℂ) (i : Site) :
    (vectorStencil g (channels ∘ alignedLayer p c) i).1 = 0 := by
  funext k
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.fst ℝ LeanDirac.C3 LeanDirac.C3)
  change eval (vectorStencil g (channels ∘ alignedLayer p c) i) = 0
  simp [vectorStencil, map_sum, eval, aligned_area_zero]

theorem aligned_transverse_area_stencil (g : LeanDirac.C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site) :
    (vectorStencil g (LeanWeakForce.fullChannelTangent
      (alignedLayer p c) (alignedTransverseDirection a b)) i).1 1 =
      spectralRulerForce g (fun j => p j * b j - c j * a j) i := by
  rw [aligned_transverse_channels]
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj (1 : Fin 3)).comp
    (ContinuousLinearMap.fst ℝ LeanDirac.C3 LeanDirac.C3)
  change eval (vectorStencil g
    (fun j => (![0, p j * b j - c j * a j, 0], ![b j, 0, 0])) i) = _
  simp [vectorStencil, map_sum, eval, spectralRulerForce, Complex.real_smul]

theorem aligned_transverse_spring_stencil (g : LeanDirac.C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site) :
    (vectorStencil g (LeanWeakForce.fullChannelTangent
      (alignedLayer p c) (alignedTransverseDirection a b)) i).2 0 =
      spectralRulerForce g b i := by
  rw [aligned_transverse_channels]
  let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj (0 : Fin 3)).comp
    (ContinuousLinearMap.snd ℝ LeanDirac.C3 LeanDirac.C3)
  change eval (vectorStencil g
    (fun j => (![0, p j * b j - c j * a j, 0], ![b j, 0, 0])) i) = _
  simp [vectorStencil, map_sum, eval, spectralRulerForce, Complex.real_smul]

/-- Exact first force row on an aligned but spatially varying occupied
background. Both perturbation fields enter the transported area. -/
theorem aligned_transverse_matter_force (g : LeanDirac.C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site) :
    (LeanWeakForce.fullForceTangent g (alignedLayer p c)
      (alignedTransverseDirection a b) i).1 0 =
      -((Complex.normSq (p i) + Complex.normSq (c i) : ℝ) : ℂ) * a i -
      star (c i) * spectralRulerForce g
        (fun j => p j * b j - c j * a j) i / 361 := by
  simp [LeanWeakForce.fullForceTangent,
    LeanWeakForce.fullLocalTangent, LeanWeakForce.fullTransportTangent,
    alignedLayer, alignedTransverseDirection, LeanDirac.c3RealPair,
    LeanDirac.density, LeanDirac.wedgeAdjoint,
    aligned_background_area_stencil_zero, aligned_transverse_area_stencil,
    LeanDirac.c3ScaleReal, Fin.sum_univ_three, Complex.real_smul] <;> ring

/-- The reciprocal regulator row contains the same area channel with the
opposite adjoint and the independent direct χ spring. -/
theorem aligned_transverse_regulator_force (g : LeanDirac.C19Lattice Site)
    (p c a b : Site → ℂ) (i : Site) :
    (LeanWeakForce.fullForceTangent g (alignedLayer p c)
      (alignedTransverseDirection a b) i).2 0 =
      -((Complex.normSq (p i) +
        calibrationWell (Complex.normSq (c i)) : ℝ) : ℂ) * b i +
      star (p i) * spectralRulerForce g
        (fun j => p j * b j - c j * a j) i / 361 +
      spectralRulerForce g b i := by
  simp [LeanWeakForce.fullForceTangent,
    LeanWeakForce.fullLocalTangent, LeanWeakForce.fullTransportTangent,
    alignedLayer, alignedTransverseDirection, LeanDirac.c3RealPair,
    LeanDirac.density, LeanDirac.wedgeAdjoint,
    aligned_background_area_stencil_zero, aligned_transverse_area_stencil,
    aligned_transverse_spring_stencil, LeanDirac.c3ScaleReal,
    Fin.sum_univ_three, Complex.real_smul] <;> ring

end
end LeanHamiltonJacobi
