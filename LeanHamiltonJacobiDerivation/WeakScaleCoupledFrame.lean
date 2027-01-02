import LeanHamiltonJacobiDerivation.WeakScaleTimeFrame
import LeanHamiltonJacobiDerivation.CoRotatingC19

/-!
# Shared area channel in the two live rotating frames

The exact occupied Ψ and χ clocks differ. Rotating a transverse test
amplitude with each background field makes their exterior-area response
share a single envelope, while the native C19 stencil retains its
derived site-clock link factor.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

private theorem weak_spectral_const_mul (g : LeanDirac.C19Lattice Site)
    (z : ℂ) (u : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => z * u j) i =
      z * spectralRulerForce g u i := by
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

def weakChiPhase (n : ℕ) : ℂ :=
  Stage1Native.V2.harmonicPhaseStep (1 / 19) 100 ^ n

theorem weak_chi_phase_unit (n : ℕ) :
    Complex.normSq (weakChiPhase n) = 1 := by
  have hk : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) 100 := by
    norm_num [Stage1Native.V2.centeredPhaseRateSq]
  unfold weakChiPhase
  rw [map_pow, (Stage1Native.V2.harmonic_phase_step_laws _ _ hk).1,
    one_pow]

def weakAreaEnvelope (R : ℝ) (A B : Site → ℂ) (i : Site) : ℂ :=
  (Real.sqrt (supportedPopulation 100 (weakCosineProfile R) i) : ℂ) *
    B i - (weakCosineProfile R i : ℂ) * A i

/-- The χ transverse onsite rate differs from its common exact carrier
only by the original C19 radial spring. The weak profile makes that
remainder inverse-cubic; it is not an independent mass or optical term. -/
theorem weak_chi_transverse_onsite_defect (R : ℝ) (hR : 1 ≤ R)
    (i : Site) :
    |supportedPopulation 100 (weakCosineProfile R) i +
      calibrationWell (weakCosineProfile R i ^ 2) - 100| ≤
      1 / R ^ 3 := by
  have heq : supportedPopulation 100 (weakCosineProfile R) i +
      calibrationWell (weakCosineProfile R i ^ 2) - 100 =
      -(12 * radialLaplacian infiniteGeometry
        (weakCosineProfile R) i / weakCosineProfile R i) := by
    dsimp [supportedPopulation, calibrationWell]
    ring
  rw [heq, abs_neg]
  exact weak_cosine_population_radial_correction R hR i

/-- The exact aligned background's matter-plus-regulator density is the
local action-selected matter clock rate. This connects the full force row
to the sitewise temporal carrier without a fitted mass term. -/
theorem weak_carrier_total_density (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) :
    Complex.normSq (weakCosineMatterCarrier R n i) +
      Complex.normSq (weakCosineChiCarrier R n i) =
      weakCosineProfile R i ^ 2 +
        supportedPopulation 100 (weakCosineProfile R) i := by
  have hsafe := supported_population_safe_band (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
  have hp : Complex.normSq (weakCosineMatterCarrier R n i) =
      supportedPopulation 100 (weakCosineProfile R) i := by
    exact LeanEinstein.infinite_clock_density _ _ _ n
      (hsafe.1 i) (hsafe.2.2 i)
  have hk : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) 100 := by
    norm_num [Stage1Native.V2.centeredPhaseRateSq]
  have hc : Complex.normSq (weakCosineChiCarrier R n i) =
      weakCosineProfile R i ^ 2 := by
    simp only [weakCosineChiCarrier, Complex.normSq_mul,
      Complex.normSq_ofReal]
    rw [LeanEinstein.infinite_clock_density 1 (1 / 19) 100 n
      (by norm_num) hk]
    ring
  rw [hp, hc]
  ring

/-- Both background fields and both perturbations enter the same native
exterior-area combination. The carrier product is derived by substitution
into the already established aligned transverse channel. -/
theorem weak_area_carrier_factor (R : ℝ) (n : ℕ)
    (A B : Site → ℂ) (i : Site) :
    weakCosineMatterCarrier R n i * (weakChiPhase n * B i) -
      weakCosineChiCarrier R n i *
        (weakCosineMatterPhase R n i * A i) =
      weakChiPhase n * weakCosineMatterPhase R n i *
        weakAreaEnvelope R A B i := by
  simp [weakCosineMatterCarrier, weakCosineChiCarrier,
    weakCosineMatterPhase, weakChiPhase, weakAreaEnvelope,
    Stage1Native.V2.clockAmplitude]
  ring

/-- After removing the two separate native clocks, the exact area
stencil contains the previously derived matter-clock C19 connection.
No gauge link or frozen coefficient is added. -/
theorem weak_area_stencil_two_clock_frame
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ)
    (A B : Site → ℂ) (i : Site) :
    star (weakCosineMatterPhase R n i) * star (weakChiPhase n) *
      spectralRulerForce asDiracGeometry
        (fun j => weakCosineMatterCarrier R n j *
            (weakChiPhase n * B j) -
          weakCosineChiCarrier R n j *
            (weakCosineMatterPhase R n j * A j)) i =
      spectralRulerForce asDiracGeometry (weakAreaEnvelope R A B) i -
        ∑ d : LeanDirac.C19Neighbor,
          ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
            (1 - star (weakCosineMatterPhase R n i) *
              weakCosineMatterPhase R n
                (asDiracGeometry.neighbor i d)) *
              weakAreaEnvelope R A B
                (asDiracGeometry.neighbor i d) := by
  have hfun :
      (fun j => weakCosineMatterCarrier R n j *
          (weakChiPhase n * B j) -
        weakCosineChiCarrier R n j *
          (weakCosineMatterPhase R n j * A j)) =
      (fun j => weakChiPhase n *
        (weakCosineMatterPhase R n j * weakAreaEnvelope R A B j)) := by
    funext j
    simpa only [mul_assoc] using weak_area_carrier_factor R n A B j
  have hy : star (weakChiPhase n) * weakChiPhase n = 1 := by
    have hyu := weak_chi_phase_unit n
    simpa [mul_comm, hyu] using Complex.mul_conj (weakChiPhase n)
  calc
    star (weakCosineMatterPhase R n i) * star (weakChiPhase n) *
        spectralRulerForce asDiracGeometry
          (fun j => weakCosineMatterCarrier R n j *
              (weakChiPhase n * B j) -
            weakCosineChiCarrier R n j *
              (weakCosineMatterPhase R n j * A j)) i =
      star (weakCosineMatterPhase R n i) *
        spectralRulerForce asDiracGeometry
          (fun j => weakCosineMatterPhase R n j *
            weakAreaEnvelope R A B j) i := by
      rw [hfun, weak_spectral_const_mul]
      rw [show star (weakCosineMatterPhase R n i) *
          star (weakChiPhase n) *
          (weakChiPhase n *
            spectralRulerForce asDiracGeometry
              (fun j => weakCosineMatterPhase R n j *
                weakAreaEnvelope R A B j) i) =
          star (weakCosineMatterPhase R n i) *
            spectralRulerForce asDiracGeometry
              (fun j => weakCosineMatterPhase R n j *
                weakAreaEnvelope R A B j) i by
        calc
          _ = star (weakCosineMatterPhase R n i) *
              (star (weakChiPhase n) * weakChiPhase n) *
              spectralRulerForce asDiracGeometry
                (fun j => weakCosineMatterPhase R n j *
                  weakAreaEnvelope R A B j) i := by ring
          _ = _ := by rw [hy]; ring]
    _ = _ := exact_site_carrier_connection asDiracGeometry
      (weakCosineMatterPhase R n) (weakAreaEnvelope R A B) i
      (weak_cosine_matter_phase_unit R hR n i)

end
end LeanHamiltonJacobi
