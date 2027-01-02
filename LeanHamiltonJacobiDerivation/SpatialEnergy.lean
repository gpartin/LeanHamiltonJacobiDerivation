import LeanHamiltonJacobiDerivation.CoupledTransverseSymbol

/-!
# Positive spatial form of the action-derived coupled symbol

The reciprocal area coefficients in `aligned_matter_mode_symbol` and
`aligned_regulator_mode_symbol` form a square. The remaining positive term
is precisely the independent direct χ spring. This is a frozen spatial
energy identity, not a conserved energy of the live two-clock history.
-/

namespace LeanHamiltonJacobi

noncomputable section

def transverseSpatialEnergy (p c L a b : ℝ) : ℝ :=
  L * (b ^ 2 + (c * a - p * b) ^ 2 / 361)

/-- The coupled C19 spatial symbol is the sum of the native χ spring and
the square of the first-order exterior-area channel. The cross term has
the coefficient fixed by the two reciprocal force rows. -/
theorem transverse_spatial_energy_square (p c L a b : ℝ) :
    L * (c ^ 2 / 361 * a ^ 2 -
      2 * (p * c / 361) * a * b +
      (1 + p ^ 2 / 361) * b ^ 2) =
      transverseSpatialEnergy p c L a b := by
  unfold transverseSpatialEnergy
  ring

/-- The spatial part cannot supply a negative quadratic energy for a
nonnegative C19 mode value, regardless of the occupied amplitudes. -/
theorem transverse_spatial_energy_nonneg (p c L a b : ℝ)
    (hL : 0 ≤ L) :
    0 ≤ L * (c ^ 2 / 361 * a ^ 2 -
      2 * (p * c / 361) * a * b +
      (1 + p ^ 2 / 361) * b ^ 2) := by
  rw [transverse_spatial_energy_square]
  unfold transverseSpatialEnergy
  positivity

/-- The determinant of the same spatial coefficient matrix is set only
by the χ background and its direct spring. It vanishes with momentum. -/
theorem transverse_spatial_symbol_determinant (p c L : ℝ) :
    (c ^ 2 * L / 361) * ((1 + p ^ 2 / 361) * L) -
      (p * c * L / 361) ^ 2 = c ^ 2 * L ^ 2 / 361 := by
  ring

end
end LeanHamiltonJacobi
