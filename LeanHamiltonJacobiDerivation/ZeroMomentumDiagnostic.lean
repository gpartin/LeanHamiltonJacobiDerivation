import LeanHamiltonJacobiDerivation.CoupledTransverseSymbol
import LeanHamiltonJacobiDerivation.WeakScaleTimeFrame

/-!
# Zero-momentum diagnostic for the two occupied transverse modes

This specialization of the exact reciprocal V3.7 force symbol shows that
the area interaction and the direct χ spring do not mix spatially constant
transverse amplitudes. Each channel has its own native carrier frequency.
It does not assert a gap, stability, or Hamilton–Jacobi dynamics at nonzero
momentum on a variable occupied background.
-/

namespace LeanHamiltonJacobi

open C19Core.CoarseGraining

noncomputable section

/-- The native C19 spatial operator vanishes on a constant scalar field. -/
theorem uniform_scalar_stencil_zero (g : LeanDirac.C19Lattice Site)
    (i : Site) :
    spectralRulerForce g (fun _ : Site => (1 : ℂ)) i = 0 := by
  simp [spectralRulerForce]

/-- At exactly zero spatial momentum, both transverse force rows decouple.
The large difference between their *native* restoring rates is therefore
not a proof that one occupied-frame slow phase can be discarded. -/
theorem uniform_zero_momentum_two_force_rows
    (g : LeanDirac.C19Lattice Site) (p c : ℝ)
    (α β : ℂ) (i : Site) :
    (LeanWeakForce.fullForceTangent g
      (alignedLayer (fun _ => (p : ℂ)) (fun _ => (c : ℂ)))
      (alignedTransverseDirection (fun _ => α) (fun _ => β)) i).1 0 =
        -(((p ^ 2 + c ^ 2 : ℝ) : ℂ)) * α ∧
    (LeanWeakForce.fullForceTangent g
      (alignedLayer (fun _ => (p : ℂ)) (fun _ => (c : ℂ)))
      (alignedTransverseDirection (fun _ => α) (fun _ => β)) i).2 0 =
        -(((p ^ 2 + calibrationWell (c ^ 2) : ℝ) : ℂ)) * β := by
  have hu : spectralRulerForce g (fun _ : Site => (1 : ℂ)) i =
      -(0 : ℂ) * (1 : ℂ) := by
    simp [uniform_scalar_stencil_zero g i]
  constructor
  · have h := aligned_matter_mode_symbol g p c 0 α β
      (fun _ : Site => 1) i hu
    convert h using 1 <;> push_cast <;> ring
  · have h := aligned_regulator_mode_symbol g p c 0 α β
      (fun _ : Site => 1) i hu
    convert h using 1 <;> push_cast <;> ring

/-- For the two exact zero-momentum native restoring rates, removing each
field's own centered carrier leaves a constant envelope in *both* channels.
This is the exact algebraic zero-momentum degeneracy that a later isolated
branch estimate must address. It does not claim packet stability. -/
theorem two_native_clock_zero_envelopes (dt p c : ℝ)
    (hm : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt (p ^ 2 + c ^ 2))
    (hc : 0 ≤ Stage1Native.V2.centeredPhaseRateSq dt
      (p ^ 2 + calibrationWell (c ^ 2))) :
    let zm := Stage1Native.V2.harmonicPhaseStep dt (p ^ 2 + c ^ 2)
    let zc := Stage1Native.V2.harmonicPhaseStep dt
      (p ^ 2 + calibrationWell (c ^ 2))
    Complex.normSq zm = 1 ∧ Complex.normSq zc = 1 ∧
      zm + star zm - 2 +
        (((dt ^ 2 * (p ^ 2 + c ^ 2) : ℝ) : ℂ)) = 0 ∧
      zc + star zc - 2 +
        (((dt ^ 2 * (p ^ 2 + calibrationWell (c ^ 2)) : ℝ) : ℂ)) = 0 := by
  dsimp only
  have htm := native_phase_step_trace dt (p ^ 2 + c ^ 2)
  have htc := native_phase_step_trace dt
    (p ^ 2 + calibrationWell (c ^ 2))
  dsimp only at htm htc
  refine ⟨(Stage1Native.V2.harmonic_phase_step_laws _ _ hm).1,
    (Stage1Native.V2.harmonic_phase_step_laws _ _ hc).1, ?_, ?_⟩
  · rw [htm]
    push_cast
    ring
  · rw [htc]
    push_cast
    ring

end
end LeanHamiltonJacobi
