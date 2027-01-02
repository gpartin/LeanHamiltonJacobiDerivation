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

end
end LeanHamiltonJacobi
