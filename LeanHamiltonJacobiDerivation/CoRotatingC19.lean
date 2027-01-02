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

end
end LeanHamiltonJacobi
