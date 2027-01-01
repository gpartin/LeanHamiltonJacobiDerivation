import C19Core.Extensions.Stencil

/-!
# The action-derived native spatial characteristic

This stage only transfers the exact C19 bond symbol and its low-momentum
estimate. It does not assert a Hamilton–Jacobi law for a varying background.
-/

namespace LeanHamiltonJacobi

open LeanDirac
noncomputable section

/-- The vacuum branch's squared native rate, retaining the action's rest gap. -/
def nativeRateSquared (k : LatticeMomentum) : ℝ :=
  chi0 ^ 2 + c19TransportSymbol k

/-- The long-wave quadratic comparison rate. -/
def quadraticRateSquared (k : LatticeMomentum) : ℝ :=
  chi0 ^ 2 + c19QuadraticSymbol k

theorem native_rate_squared_nonnegative (k : LatticeMomentum) :
    0 ≤ nativeRateSquared k := by
  unfold nativeRateSquared
  exact add_nonneg (sq_nonneg _) (c19_transport_symbol_nonnegative k)

/-- The same constant rest gap cancels in the spatial characteristic error. -/
theorem native_characteristic_error (k : LatticeMomentum) (r : ℝ)
    (hr : 0 ≤ r) (hk : ∀ axis, |k axis| ≤ r) (hsmall : 2 * r ≤ 1) :
    |nativeRateSquared k - quadraticRateSquared k| ≤ 40 * r ^ 4 := by
  have h := c19_spatial_remainder_bound k r hr hk hsmall
  simpa [nativeRateSquared, quadraticRateSquared, c19SpatialRemainder]
    using h

/-- The second moment fixes the coefficient of every principal axis. -/
theorem native_axis_second_moment (a b : Fin 3) :
    c19SecondMoment a b = if a = b then 12 else 0 :=
  c19_second_moment_isotropic a b

end
end LeanHamiltonJacobi
