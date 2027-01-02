import LeanHamiltonJacobiDerivation.WeakScaleAreaResidual
import C19Core.Extensions.CoarseGraining.CarrierRotation

/-!
# Exact native time operator in the site-dependent occupied frame

C19Core removes a common carrier from the centered update. On the exact
weak occupied history the matter carrier depends on site, so this module
applies the same algebra at one site and retains the spatial link factors
proved separately. No continuum time derivative is inserted here.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

theorem centered_unit_carrier_factor (p z old now next : ℂ)
    (hp : star p * p = 1) (hz : star z * z = 1) :
    star (p * z) *
      (p * z * z * next - 2 * (p * z) * now + p * old) =
      z * next - 2 * now + star z * old := by
  rw [star_mul]
  calc
    _ = (star p * p) * (star z * z) * z * next -
      2 * (star p * p) * (star z * z) * now +
      (star p * p) * star z * old := by ring
    _ = z * next - 2 * now + star z * old := by
      rw [hp, hz]
      ring

/-- The full centered time difference after local removal of the exact
site clock. It is an identity for any test triple, not a packet solution. -/
theorem weak_cosine_centered_time_factor (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) (old now next : ℂ) :
    let z := Stage1Native.V2.harmonicPhaseStep (1 / 19)
      (weakCosineProfile R i ^ 2 +
        supportedPopulation 100 (weakCosineProfile R) i)
    star (weakCosineMatterPhase R (n + 1) i) *
      (weakCosineMatterPhase R (n + 2) i * next -
        2 * weakCosineMatterPhase R (n + 1) i * now +
        weakCosineMatterPhase R n i * old) =
      z * next - 2 * now + star z * old := by
  let k := weakCosineProfile R i ^ 2 +
    supportedPopulation 100 (weakCosineProfile R) i
  let z := Stage1Native.V2.harmonicPhaseStep (1 / 19) k
  have hsafe := supported_population_safe_band (weakCosineProfile R)
    (weak_cosine_band R hR) (weak_cosine_radial_bound R hR)
  have hzsq : Complex.normSq z = 1 :=
    (Stage1Native.V2.harmonic_phase_step_laws _ _ (hsafe.2.2 i)).1
  have hzs : star z * z = 1 := by
    simpa [mul_comm, hzsq] using Complex.mul_conj z
  have hpowsq : Complex.normSq (z ^ n) = 1 := by
    rw [map_pow, hzsq, one_pow]
  have hp : star (z ^ n) * z ^ n = 1 := by
    simpa [mul_comm, hpowsq] using Complex.mul_conj (z ^ n)
  have hpow1 : z ^ (n + 1) = z ^ n * z := by rw [pow_succ]
  have hpow2 : z ^ (n + 2) = (z ^ n * z) * z := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow1]
  change star (z ^ (n + 1)) *
    (z ^ (n + 2) * next - 2 * z ^ (n + 1) * now +
      z ^ n * old) = z * next - 2 * now + star z * old
  rw [hpow1, hpow2]
  exact centered_unit_carrier_factor (z ^ n) z old now next hp hzs

theorem native_phase_step_trace (dt k : ℝ) :
    let z := Stage1Native.V2.harmonicPhaseStep dt k
    z + star z = (((2 - dt ^ 2 * k : ℝ) : ℂ)) := by
  dsimp only
  apply Complex.ext
  · rw [Complex.add_re,
      show (star (Stage1Native.V2.harmonicPhaseStep dt k)).re =
        (Stage1Native.V2.harmonicPhaseStep dt k).re from rfl,
      Complex.ofReal_re]
    change (1 - dt ^ 2 * k / 2) + (1 - dt ^ 2 * k / 2) =
      2 - dt ^ 2 * k
    ring
  · rw [Complex.add_im,
      show (star (Stage1Native.V2.harmonicPhaseStep dt k)).im =
        -(Stage1Native.V2.harmonicPhaseStep dt k).im from rfl,
      Complex.ofReal_im]
    change dt * Real.sqrt (Stage1Native.V2.centeredPhaseRateSq dt k) +
      -(dt * Real.sqrt (Stage1Native.V2.centeredPhaseRateSq dt k)) = 0
    ring

/-- The local occupied restoring rate cancels exactly when the centered
time operator is expressed relative to its own native matter clock.
The surviving first- and second-difference coefficients are the actual
complex carrier components, not an assigned continuum time derivative. -/
theorem weak_cosine_centered_time_split (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) (old now next : ℂ) :
    let k := weakCosineProfile R i ^ 2 +
      supportedPopulation 100 (weakCosineProfile R) i
    let z := Stage1Native.V2.harmonicPhaseStep (1 / 19) k
    star (weakCosineMatterPhase R (n + 1) i) *
      (weakCosineMatterPhase R (n + 2) i * next -
        2 * weakCosineMatterPhase R (n + 1) i * now +
        weakCosineMatterPhase R n i * old) +
      (((1 / 19 : ℝ) ^ 2 * k : ℝ) : ℂ) * now =
      ((z.re : ℝ) : ℂ) * (next - 2 * now + old) +
        (((z.im : ℝ) : ℂ) * Complex.I) * (next - old) := by
  let k := weakCosineProfile R i ^ 2 +
    supportedPopulation 100 (weakCosineProfile R) i
  let z := Stage1Native.V2.harmonicPhaseStep (1 / 19) k
  have hfactor := weak_cosine_centered_time_factor R hR n i old now next
  have htrace : z + star z =
      (((2 - (1 / 19 : ℝ) ^ 2 * k : ℝ) : ℂ)) :=
    native_phase_step_trace (1 / 19) k
  have hsplit := centered_carrier_split z old now next
  change star (weakCosineMatterPhase R (n + 1) i) *
    (weakCosineMatterPhase R (n + 2) i * next -
      2 * weakCosineMatterPhase R (n + 1) i * now +
      weakCosineMatterPhase R n i * old) +
      (((1 / 19 : ℝ) ^ 2 * k : ℝ) : ℂ) * now =
      ((z.re : ℝ) : ℂ) * (next - 2 * now + old) +
        (((z.im : ℝ) : ℂ) * Complex.I) * (next - old)
  rw [hfactor]
  calc
    z * next - 2 * now + star z * old +
        (((1 / 19 : ℝ) ^ 2 * k : ℝ) : ℂ) * now =
      z * (next - now) - star z * (now - old) := by
      calc
        _ = z * (next - now) - star z * (now - old) +
          (z + star z - 2 +
            (((1 / 19 : ℝ) ^ 2 * k : ℝ) : ℂ)) * now := by ring
        _ = _ := by rw [htrace]; push_cast; ring
    _ = ((z.re : ℝ) : ℂ) * (next - 2 * now + old) +
        (((z.im : ℝ) : ℂ) * Complex.I) * (next - old) := hsplit

end
end LeanHamiltonJacobi
