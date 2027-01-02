import LeanHamiltonJacobiDerivation.WeakScaleCoupledFrame

/-!
# Exact centered time operator in the occupied χ frame

The live χ carrier of the prepared weak family has the common exact
native rate 100. Its centered time operator is split here without setting
χ to a static background or changing the V3.7 update.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

/-- Removing the common χ carrier leaves the native first and second
centered differences, with its exact local restoring rate canceled. -/
theorem weak_chi_centered_time_split (n : ℕ)
    (old now next : ℂ) :
    let z := Stage1Native.V2.harmonicPhaseStep (1 / 19) 100
    star (weakChiPhase (n + 1)) *
      (weakChiPhase (n + 2) * next -
        2 * weakChiPhase (n + 1) * now +
        weakChiPhase n * old) +
      (((1 / 19 : ℝ) ^ 2 * 100 : ℝ) : ℂ) * now =
      ((z.re : ℝ) : ℂ) * (next - 2 * now + old) +
        (((z.im : ℝ) : ℂ) * Complex.I) * (next - old) := by
  let z := Stage1Native.V2.harmonicPhaseStep (1 / 19) 100
  have hk : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) 100 := by
    norm_num [Stage1Native.V2.centeredPhaseRateSq]
  have hzsq : Complex.normSq z = 1 :=
    (Stage1Native.V2.harmonic_phase_step_laws _ _ hk).1
  have hzs : star z * z = 1 := by
    simpa [mul_comm, hzsq] using Complex.mul_conj z
  have hpowsq : Complex.normSq (z ^ n) = 1 := by
    rw [map_pow, hzsq, one_pow]
  have hp : star (z ^ n) * z ^ n = 1 := by
    simpa [mul_comm, hpowsq] using Complex.mul_conj (z ^ n)
  have hpow1 : z ^ (n + 1) = z ^ n * z := by rw [pow_succ]
  have hpow2 : z ^ (n + 2) = (z ^ n * z) * z := by
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow1]
  have hfactor : star (weakChiPhase (n + 1)) *
      (weakChiPhase (n + 2) * next -
        2 * weakChiPhase (n + 1) * now +
        weakChiPhase n * old) =
      z * next - 2 * now + star z * old := by
    change star (z ^ (n + 1)) *
      (z ^ (n + 2) * next - 2 * z ^ (n + 1) * now +
        z ^ n * old) = _
    rw [hpow1, hpow2]
    exact centered_unit_carrier_factor (z ^ n) z old now next hp hzs
  have htrace : z + star z =
      (((2 - (1 / 19 : ℝ) ^ 2 * 100 : ℝ) : ℂ)) :=
    native_phase_step_trace (1 / 19) 100
  have hsplit := centered_carrier_split z old now next
  change star (weakChiPhase (n + 1)) *
      (weakChiPhase (n + 2) * next -
        2 * weakChiPhase (n + 1) * now +
        weakChiPhase n * old) +
      (((1 / 19 : ℝ) ^ 2 * 100 : ℝ) : ℂ) * now =
      ((z.re : ℝ) : ℂ) * (next - 2 * now + old) +
        (((z.im : ℝ) : ℂ) * Complex.I) * (next - old)
  rw [hfactor]
  calc
    z * next - 2 * now + star z * old +
        (((1 / 19 : ℝ) ^ 2 * 100 : ℝ) : ℂ) * now =
      z * (next - now) - star z * (now - old) := by
      calc
        _ = z * (next - now) - star z * (now - old) +
          (z + star z - 2 +
            (((1 / 19 : ℝ) ^ 2 * 100 : ℝ) : ℂ)) * now := by ring
        _ = _ := by rw [htrace]; push_cast; ring
    _ = ((z.re : ℝ) : ℂ) * (next - 2 * now + old) +
        (((z.im : ℝ) : ℂ) * Complex.I) * (next - old) := hsplit

end
end LeanHamiltonJacobi
