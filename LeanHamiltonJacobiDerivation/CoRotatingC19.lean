import LeanHamiltonJacobiDerivation.SlowLiveAreaResidual

/-!
# Exact site-dependent carrier connection in the native C19 stencil

C19Core's `CarrierRotation` treats a common phase. The occupied slow family
has a different matter phase at each site. The link term below is the exact
correction from the same native stencil, with no added gauge field or link.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction
open C19Core.CoarseGraining

noncomputable section

/-- Removing a unit carrier at a site introduces a definite neighbor phase
factor `star (z i) * z neighbor` in the unchanged C19 stencil. -/
theorem exact_site_carrier_connection
    (g : LeanDirac.C19Lattice Site) (z u : Site → ℂ) (i : Site)
    (hz : Complex.normSq (z i) = 1) :
    star (z i) * spectralRulerForce g (fun j => z j * u j) i =
      spectralRulerForce g u i -
        ∑ d : LeanDirac.C19Neighbor,
          ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
            (1 - star (z i) * z (g.neighbor i d)) *
              u (g.neighbor i d) := by
  have hunit : star (z i) * z i = 1 := by
    simpa [mul_comm, hz] using Complex.mul_conj (z i)
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  calc
    star (z i) *
        (((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
          (z (g.neighbor i d) * u (g.neighbor i d) - z i * u i)) =
      ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
        (u (g.neighbor i d) - u i) -
      ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
        (1 - star (z i) * z (g.neighbor i d)) *
          u (g.neighbor i d) := by
      calc
        _ = ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
              star (z i) * z (g.neighbor i d) *
                u (g.neighbor i d) -
            (star (z i) * z i) *
              ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) * u i := by ring
        _ = _ := by rw [hunit]; ring

def slowCosineMatterPhase (R : ℝ) (n : ℕ) (i : Site) : ℂ :=
  Stage1Native.V2.harmonicPhaseStep (1 / 19)
    (slowCosineProfile R i ^ 2 +
      supportedPopulation 100 (slowCosineProfile R) i) ^ n

theorem slow_cosine_matter_phase_unit (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) :
    Complex.normSq (slowCosineMatterPhase R n i) = 1 := by
  have hsafe := supported_population_safe_band (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR)
  have hk := hsafe.2.2 i
  unfold slowCosineMatterPhase
  rw [map_pow, (Stage1Native.V2.harmonic_phase_step_laws _ _ hk).1,
    one_pow]

/-- The phase connection on the exact nonuniform occupied family is a
derived comparison of neighboring matter clocks, not a lattice register. -/
theorem slow_cosine_exact_phase_connection
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (u : Site → ℂ) (i : Site) :
    star (slowCosineMatterPhase R n i) *
        spectralRulerForce asDiracGeometry
          (fun j => slowCosineMatterPhase R n j * u j) i =
      spectralRulerForce asDiracGeometry u i -
        ∑ d : LeanDirac.C19Neighbor,
          ((2 * LeanDirac.c19Weight d : ℝ) : ℂ) *
            (1 - star (slowCosineMatterPhase R n i) *
              slowCosineMatterPhase R n
                (asDiracGeometry.neighbor i d)) *
              u (asDiracGeometry.neighbor i d) := by
  exact exact_site_carrier_connection asDiracGeometry
    (slowCosineMatterPhase R n) u i
    (slow_cosine_matter_phase_unit R hR n i)

/-- A unit carrier's native link factor differs from one by exactly the
ordinary norm difference between its values at the two sites. -/
theorem unit_connection_defect_norm {zi zj : ℂ} (hz : ‖zi‖ = 1) :
    ‖1 - star zi * zj‖ = ‖zi - zj‖ := by
  have hsq : Complex.normSq zi = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hunit : star zi * zi = 1 := by
    simpa [mul_comm, hsq] using Complex.mul_conj zi
  rw [show 1 - star zi * zj = star zi * (zi - zj) by
    rw [mul_sub, hunit]]
  rw [norm_mul, norm_star, hz, one_mul]

/-- The exact occupied connection has an explicit finite-tick link bound.
It is not uniformly small when the number of ticks scales with `R`. -/
theorem slow_cosine_phase_connection_defect_bound
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (i : Site)
    (d : LeanDirac.C19Neighbor) :
    ‖1 - star (slowCosineMatterPhase R n i) *
      slowCosineMatterPhase R n (asDiracGeometry.neighbor i d)‖ ≤
        25 * (n : ℝ) / R := by
  let j := asDiracGeometry.neighbor i d
  let k (x : Site) := slowCosineProfile R x ^ 2 +
    supportedPopulation 100 (slowCosineProfile R) x
  let step (x : Site) := Stage1Native.V2.harmonicPhaseStep (1 / 19) (k x)
  have hsafe := supported_population_safe_band (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR)
  have hi : ‖step i‖ = 1 :=
    native_phase_step_unit (1 / 19) (k i) (hsafe.2.2 i)
  have hj : ‖step j‖ = 1 :=
    native_phase_step_unit (1 / 19) (k j) (hsafe.2.2 j)
  have hphase : ‖step i - step j‖ ≤ 25 / R :=
    slow_cosine_matter_phase_neighbor_bound R hR i d
  have hpow : ‖slowCosineMatterPhase R n i‖ = 1 := by
    change ‖(step i) ^ n‖ = 1
    rw [norm_pow, hi, one_pow]
  change ‖1 - star ((step i) ^ n) * (step j) ^ n‖ ≤
    25 * (n : ℝ) / R
  calc
    _ = ‖(step i) ^ n - (step j) ^ n‖ :=
      unit_connection_defect_norm hpow
    _ ≤ (n : ℝ) * ‖step i - step j‖ :=
      unit_phase_power_error hi hj n
    _ ≤ (n : ℝ) * (25 / R) :=
      mul_le_mul_of_nonneg_left hphase (Nat.cast_nonneg n)
    _ = 25 * (n : ℝ) / R := by ring

/-- Consecutive phase comparisons telescope. This is an algebraic property
of site clocks, and adds no independent curvature or gauge degree of freedom. -/
theorem unit_phase_link_compose (zi zj zk : ℂ)
    (hj : Complex.normSq zj = 1) :
    (star zi * zj) * (star zj * zk) = star zi * zk := by
  have hunit : zj * star zj = 1 := by
    simpa [hj] using Complex.mul_conj zj
  calc
    _ = star zi * (zj * star zj) * zk := by ring
    _ = star zi * zk := by rw [hunit, mul_one]

/-- A four-link loop made solely from unit site-clock comparisons has
trivial holonomy. This applies to a cube plaquette without assuming a new
fundamental link field. -/
theorem unit_phase_four_link_loop (zi zj zk zl : ℂ)
    (hi : Complex.normSq zi = 1)
    (hj : Complex.normSq zj = 1)
    (hk : Complex.normSq zk = 1)
    (hl : Complex.normSq zl = 1) :
    (star zi * zj) * (star zj * zk) *
      (star zk * zl) * (star zl * zi) = 1 := by
  rw [unit_phase_link_compose zi zj zk hj,
    unit_phase_link_compose zi zk zl hk,
    unit_phase_link_compose zi zl zi hl]
  simpa [mul_comm, hi] using Complex.mul_conj zi

theorem slow_cosine_four_site_phase_loop
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ)
    (i j k l : Site) :
    (star (slowCosineMatterPhase R n i) *
      slowCosineMatterPhase R n j) *
    (star (slowCosineMatterPhase R n j) *
      slowCosineMatterPhase R n k) *
    (star (slowCosineMatterPhase R n k) *
      slowCosineMatterPhase R n l) *
    (star (slowCosineMatterPhase R n l) *
      slowCosineMatterPhase R n i) = 1 := by
  exact unit_phase_four_link_loop _ _ _ _
    (slow_cosine_matter_phase_unit R hR n i)
    (slow_cosine_matter_phase_unit R hR n j)
    (slow_cosine_matter_phase_unit R hR n k)
    (slow_cosine_matter_phase_unit R hR n l)

theorem slow_cosine_matter_phase_norm (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) :
    ‖slowCosineMatterPhase R n i‖ = 1 := by
  have hsq := slow_cosine_matter_phase_unit R hR n i
  rw [Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (slowCosineMatterPhase R n i)]

/-- Although a connection can accumulate finite phase across many ticks,
its change during one native tick is controlled by the inverse background
scale. This is the time-slow coefficient needed for a future adiabatic gate. -/
theorem slow_cosine_phase_connection_tick_drift
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (i : Site)
    (d : LeanDirac.C19Neighbor) :
    ‖(star (slowCosineMatterPhase R (n + 1) i) *
        slowCosineMatterPhase R (n + 1)
          (asDiracGeometry.neighbor i d)) -
      (star (slowCosineMatterPhase R n i) *
        slowCosineMatterPhase R n
          (asDiracGeometry.neighbor i d))‖ ≤ 25 / R := by
  let j := asDiracGeometry.neighbor i d
  let step (x : Site) := Stage1Native.V2.harmonicPhaseStep (1 / 19)
    (slowCosineProfile R x ^ 2 +
      supportedPopulation 100 (slowCosineProfile R) x)
  let z (m : ℕ) (x : Site) := slowCosineMatterPhase R m x
  have hrec (x : Site) : z (n + 1) x = z n x * step x := by
    dsimp [z, slowCosineMatterPhase, step]
    rw [pow_succ]
  have heq :
      (star (z (n + 1) i) * z (n + 1) j) -
        (star (z n i) * z n j) =
      (star (z n i) * z n j) *
        (star (step i) * step j - 1) := by
    rw [hrec i, hrec j, star_mul]
    ring
  have hnorm : ‖star (z n i) * z n j‖ = 1 := by
    rw [norm_mul, norm_star]
    simp only [z, slow_cosine_matter_phase_norm R hR n,
      one_mul]
  have hstep : ‖1 - star (step i) * step j‖ ≤ 25 / R := by
    simpa only [j, step, slowCosineMatterPhase, pow_one,
      Nat.cast_one, mul_one] using
      (slow_cosine_phase_connection_defect_bound R hR 1 i d)
  change ‖(star (z (n + 1) i) * z (n + 1) j) -
    (star (z n i) * z n j)‖ ≤ 25 / R
  rw [heq, norm_mul, hnorm, one_mul, norm_sub_rev]
  exact hstep

end
end LeanHamiltonJacobi
