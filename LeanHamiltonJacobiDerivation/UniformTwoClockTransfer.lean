import LeanHamiltonJacobiDerivation.SpatialEnergy
import LeanHamiltonJacobiDerivation.ZeroMomentumDiagnostic

/-!
# Unit-envelope diagnostic for the centered two-clock transverse symbol

The two native carrier steps and reciprocal spatial coefficients below come
from the exact centered tangent. Evaluating its coupled symbol at unit
envelope multiplier diagnoses the zero-momentum crossing. This calculation
does not assert the existence or stability of a separated moving branch.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

#check LeanHamiltonJacobi.native_phase_step_trace
#check LeanHamiltonJacobi.transverse_spatial_symbol_determinant

def uniformMatterAtOne (h p c L : ℝ) : ℂ :=
  let z := Stage1Native.V2.harmonicPhaseStep h (p ^ 2 + c ^ 2)
  z + star z -
    (((2 - h ^ 2 * (p ^ 2 + c ^ 2 + c ^ 2 * L / 361) : ℝ) : ℂ))

def uniformChiAtOne (h p c L : ℝ) : ℂ :=
  let y := Stage1Native.V2.harmonicPhaseStep h
    (p ^ 2 + calibrationWell (c ^ 2))
  y + star y -
    (((2 - h ^ 2 * (p ^ 2 + calibrationWell (c ^ 2) +
      (1 + p ^ 2 / 361) * L) : ℝ) : ℂ))

def uniformCrossAtOne (h p c L : ℝ) : ℂ :=
  (((h ^ 2 * p * c * L / 361 : ℝ) : ℂ))

/-- The full centered carrier trace cancels the onsite native rate in the
matter row. Only the action-derived C19 spatial response remains. -/
theorem uniform_matter_at_one_spatial (h p c L : ℝ) :
    uniformMatterAtOne h p c L =
      (((h ^ 2 * c ^ 2 * L / 361 : ℝ) : ℂ)) := by
  dsimp only [uniformMatterAtOne]
  rw [native_phase_step_trace]
  push_cast
  ring

/-- The χ carrier likewise cancels its own onsite native rate, while the
direct χ spring and reciprocal area response both survive. -/
theorem uniform_chi_at_one_spatial (h p c L : ℝ) :
    uniformChiAtOne h p c L =
      (((h ^ 2 * (1 + p ^ 2 / 361) * L : ℝ) : ℂ)) := by
  dsimp only [uniformChiAtOne]
  rw [native_phase_step_trace]
  push_cast
  ring

/-- The determinant of the actual two-clock centered symbol at unit
envelope multiplier is quadratic in the C19 spatial eigenvalue. Its
coefficient comes from the direct χ spring after reciprocal area mixing
cancels. The zero at L=0 is not an isolated scalar band. -/
theorem uniform_two_clock_unit_determinant (h p c L : ℝ) :
    uniformMatterAtOne h p c L * uniformChiAtOne h p c L -
      uniformCrossAtOne h p c L ^ 2 =
        (((h ^ 4 * c ^ 2 * L ^ 2 / 361 : ℝ) : ℂ)) := by
  rw [uniform_matter_at_one_spatial, uniform_chi_at_one_spatial]
  unfold uniformCrossAtOne
  push_cast
  ring

end
end LeanHamiltonJacobi
