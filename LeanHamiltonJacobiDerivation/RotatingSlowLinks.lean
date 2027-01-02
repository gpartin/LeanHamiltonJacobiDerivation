import LeanHamiltonJacobiDerivation.LiveTransverseResidual
import LeanHamiltonJacobiDerivation.OccupiedSlowFamily
import LeanHamiltonJacobiDerivation.NativeForceBridge

/-!
# Link control on the exact rotating occupied history

The χ component has a common unit-modulus native clock. Its spatial link
variation is therefore the profile variation at every tick. The matter
clock depends on site and requires a separate phase-shear estimate.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

def slowCosineChiCarrier (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n *
    (slowCosineProfile R i : ℂ)

theorem slow_cosine_chi_clock_unit (n : ℕ) :
    ‖Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n‖ = 1 := by
  have hrate : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) 100 := by
    norm_num [Stage1Native.V2.centeredPhaseRateSq]
  have hsq : Complex.normSq
      (Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n) = 1 := by
    simpa using Stage1Native.V2.clock_norm 1 (1 / 19) 100 n hrate
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg
    (Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n)]

/-- The actual χ carrier's link variation remains at most 1/(4R) at every
native tick, including after arbitrarily many common clock rotations. -/
theorem slow_cosine_live_chi_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) (d : C19Neighbor) :
    ‖slowCosineChiCarrier R n i -
      slowCosineChiCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
        1 / (4 * R) := by
  have heq : slowCosineChiCarrier R n i -
      slowCosineChiCarrier R n (asDiracGeometry.neighbor i d) =
      Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n *
        ((slowCosineProfile R i -
          slowCosineProfile R (asDiracGeometry.neighbor i d) : ℝ) : ℂ) := by
    simp only [slowCosineChiCarrier]
    push_cast
    ring
  rw [heq, norm_mul, slow_cosine_chi_clock_unit, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simpa only [asDiracGeometry] using slow_cosine_neighbor_bound R hR i d

end
end LeanHamiltonJacobi
