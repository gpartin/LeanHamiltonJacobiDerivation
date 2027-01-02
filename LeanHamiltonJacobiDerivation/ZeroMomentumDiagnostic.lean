import LeanHamiltonJacobiDerivation.CoupledTransverseSymbol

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
  · simpa using aligned_matter_mode_symbol g p c 0 α β
      (fun _ : Site => 1) i hu
  · simpa using aligned_regulator_mode_symbol g p c 0 α β
      (fun _ : Site => 1) i hu

end
end LeanHamiltonJacobi
