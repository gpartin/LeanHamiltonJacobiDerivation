import LeanHamiltonJacobiDerivation.OccupiedProfileBalance

/-!
# Uniform safety gate for a slowly varying occupied χ profile

The hypotheses are geometric bounds on a profile, not a supplied force law.
The native Euler balance then calculates the Ψ occupation. A separate
construction must supply an actual family satisfying these bounds.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open LeanEinstein.V37WeakSourceBalance

noncomputable section

/-- The exact radial balance selects an occupied matter population in this
range from the χ profile and its C19 curvature; the bound is not a chosen
background coupling. -/
theorem supported_population_bounds (f : Site → ℝ)
    (hf : ∀ i, 18 ≤ f i ∧ f i ≤ 19)
    (hL : ∀ i, |radialLaplacian infiniteGeometry f i| ≤ 4)
    (i : Site) :
    97 ≤ supportedPopulation 100 f i ∧
      supportedPopulation 100 f i ≤ 104 := by
    obtain ⟨flo, fhi⟩ := hf i
    have fpos : 0 < f i := by linarith
    have a0 : 0 ≤ 361 - f i ^ 2 := by nlinarith
    have a37 : 361 - f i ^ 2 ≤ 37 := by nlinarith
    have apow := pow_le_pow_left₀ a0 a37 5
    have t0 : 0 ≤ 3 * (361 - f i ^ 2) ^ 5 / 19 ^ 8 := by positivity
    have t1 : 3 * (361 - f i ^ 2) ^ 5 / 19 ^ 8 ≤ 1 := by
      norm_num at apow ⊢
      nlinarith
    have L := abs_le.mp (hL i)
    have lbound : -3 ≤ 12 * radialLaplacian infiniteGeometry f i / f i ∧
        12 * radialLaplacian infiniteGeometry f i / f i ≤ 3 := by
      constructor
      · apply (le_div_iff₀ fpos).2
        nlinarith [L.1]
      · apply (div_le_iff₀ fpos).2
        nlinarith [L.2]
    have form : supportedPopulation 100 f i =
        100 + 3 * (361 - f i ^ 2) ^ 5 / 19 ^ 8 -
          12 * radialLaplacian infiniteGeometry f i / f i := by
      unfold supportedPopulation
      ring
    rw [form]
    constructor <;> linarith

/-- A narrow positive χ band and a modest C19 curvature ensure that the
action-derived matter population is nonnegative and both native centered
phase factors are admissible. -/
theorem supported_population_safe_band (f : Site → ℝ)
    (hf : ∀ i, 18 ≤ f i ∧ f i ≤ 19)
    (hL : ∀ i, |radialLaplacian infiniteGeometry f i| ≤ 4) :
    (∀ i, 0 ≤ supportedPopulation 100 f i) ∧
    0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) 100 ∧
    (∀ i, 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19)
      (f i ^ 2 + supportedPopulation 100 f i)) := by
  have bounds (i : Site) :
      97 ≤ supportedPopulation 100 f i ∧
      supportedPopulation 100 f i ≤ 104 :=
    supported_population_bounds f hf hL i
  refine ⟨(fun i => le_trans (by norm_num) (bounds i).1), ?_, ?_⟩
  · norm_num [Stage1Native.V2.centeredPhaseRateSq]
  · intro i
    obtain ⟨flo, fhi⟩ := hf i
    obtain ⟨plo, phi⟩ := bounds i
    have k0 : 0 ≤ f i ^ 2 + supportedPopulation 100 f i :=
      add_nonneg (sq_nonneg _) (by linarith)
    have kmax : f i ^ 2 + supportedPopulation 100 f i ≤ 4 * 19 ^ 2 := by
      nlinarith
    unfold Stage1Native.V2.centeredPhaseRateSq
    apply mul_nonneg k0
    nlinarith

/-- Under the same profile bounds, the unchanged native centered update has
an exact occupied two-field rotating history. -/
theorem safe_band_exact_step (f : Site → ℝ)
    (hf : ∀ i, 18 ≤ f i ∧ f i ≤ 19)
    (hL : ∀ i, |radialLaplacian infiniteGeometry f i| ≤ 4)
    (n : ℕ) :
    let q := rotatingLayers (1 / 19) 100 f (supportedPopulation 100 f)
    LeanEinstein.EulerStepForSitePotential
      (LeanEinstein.Stage1.incidentPotential infiniteGeometry) 1 (1 / 19)
      (q n) (q (n + 1)) (q (n + 2)) := by
  obtain ⟨hocc, hk, hp⟩ := supported_population_safe_band f hf hL
  apply supported_rotating_step (1 / 19) 100 f (by norm_num)
  · intro i
    have hi := (hf i).1
    linarith
  · exact hocc
  · exact hk
  · exact hp

end
end LeanHamiltonJacobi
