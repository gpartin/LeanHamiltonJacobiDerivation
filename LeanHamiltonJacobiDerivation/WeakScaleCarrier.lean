import LeanHamiltonJacobiDerivation.WeakScalePhase
import LeanHamiltonJacobiDerivation.SlowLiveAreaResidual

/-!
# Both live carriers on the exact weak-scale occupied history

The χ clock is common to every site. The matter clock varies with the
action-selected occupation. The two estimates keep those clocks distinct
and retain the explicit elapsed-tick factor.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

def weakCosineChiCarrier (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n *
    (weakCosineProfile R i : ℂ)

def weakCosineMatterCarrier (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.clockAmplitude
    (supportedPopulation 100 (weakCosineProfile R) i) (1 / 19)
    (weakCosineProfile R i ^ 2 +
      supportedPopulation 100 (weakCosineProfile R) i) n

theorem weak_cosine_live_chi_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) (d : C19Neighbor) :
    ‖weakCosineChiCarrier R n i -
      weakCosineChiCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
        1 / (4 * R ^ 3) := by
  have heq : weakCosineChiCarrier R n i -
      weakCosineChiCarrier R n (asDiracGeometry.neighbor i d) =
      Stage1Native.V2.clockAmplitude 1 (1 / 19) 100 n *
        ((weakCosineProfile R i -
          weakCosineProfile R (asDiracGeometry.neighbor i d) : ℝ) : ℂ) := by
    simp only [weakCosineChiCarrier]
    push_cast
    ring
  rw [heq, norm_mul, slow_cosine_chi_clock_unit, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  simpa only [asDiracGeometry] using weak_cosine_neighbor_bound R hR i d

theorem weak_cosine_matter_amplitude_neighbor_bound
    (R : ℝ) (hR : 1 ≤ R) (i : Site) (d : C19Neighbor) :
    |Real.sqrt (supportedPopulation 100 (weakCosineProfile R) i) -
      Real.sqrt (supportedPopulation 100 (weakCosineProfile R)
        (infiniteGeometry.neighbor i d))| ≤ 3 / R ^ 3 := by
  have hi := (supported_population_bounds (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR) i).1
  have hj := (supported_population_bounds (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
      (infiniteGeometry.neighbor i d)).1
  exact (sqrt_link_le_original_link (by linarith [hi])
    (by linarith [hj])).trans
      (weak_cosine_population_neighbor_bound R hR i d)

/-- The exact Ψ carrier link retains its native-time growth. -/
theorem weak_cosine_live_matter_neighbor_bound
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ)
    (i : Site) (d : C19Neighbor) :
    ‖weakCosineMatterCarrier R n i -
      weakCosineMatterCarrier R n (asDiracGeometry.neighbor i d)‖ ≤
      (275 * (n : ℝ) + 3) / R ^ 3 := by
  let j := infiniteGeometry.neighbor i d
  let q (x : Site) := supportedPopulation 100 (weakCosineProfile R) x
  let k (x : Site) := weakCosineProfile R x ^ 2 + q x
  have hsafe := supported_population_safe_band (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
  have hki : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) (k i) :=
    hsafe.2.2 i
  have hkj : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) (k j) :=
    hsafe.2.2 j
  have hqhi := (supported_population_bounds (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR) i).2
  have hsqrt : Real.sqrt (q i) ≤ 11 := by
    have hq0 : 0 ≤ q i := hsafe.1 i
    have hsq := Real.sq_sqrt hq0
    nlinarith [Real.sqrt_nonneg (q i)]
  have hphase :
      ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) (k i) -
        Stage1Native.V2.harmonicPhaseStep (1 / 19) (k j)‖ ≤
        25 / R ^ 3 :=
    weak_cosine_matter_phase_neighbor_bound R hR i d
  have hamp : |Real.sqrt (q i) - Real.sqrt (q j)| ≤ 3 / R ^ 3 :=
    weak_cosine_matter_amplitude_neighbor_bound R hR i d
  have hcarrier := native_matter_clock_link (q i) (q j) (1 / 19)
    (k i) (k j) n hki hkj
  change ‖Stage1Native.V2.clockAmplitude (q i) (1 / 19) (k i) n -
    Stage1Native.V2.clockAmplitude (q j) (1 / 19) (k j) n‖ ≤
      (275 * (n : ℝ) + 3) / R ^ 3
  calc
    _ ≤ (n : ℝ) * Real.sqrt (q i) *
          ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) (k i) -
            Stage1Native.V2.harmonicPhaseStep (1 / 19) (k j)‖ +
          |Real.sqrt (q i) - Real.sqrt (q j)| := hcarrier
    _ ≤ (n : ℝ) * 11 * (25 / R ^ 3) + 3 / R ^ 3 := by
      have hRpos : 0 < R := by linarith
      gcongr <;> first | assumption | positivity
    _ = (275 * (n : ℝ) + 3) / R ^ 3 := by ring

end
end LeanHamiltonJacobi
