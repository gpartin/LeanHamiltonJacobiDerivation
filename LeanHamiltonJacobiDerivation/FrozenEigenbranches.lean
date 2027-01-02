import LeanHamiltonJacobiDerivation.CoupledTransverseSymbol

/-!
# Algebraic branches of the action-derived frozen transverse symbol

These are the two eigenvalues of the real reciprocal two-channel symbol.
They are only local frozen diagnostics; the exact occupied rotating history
has site-dependent matter clocks and time-dependent coupled coefficients.
-/

namespace LeanHamiltonJacobi

noncomputable section

def frozenDiscriminant (a d b : ℝ) : ℝ := (a - d) ^ 2 + 4 * b ^ 2

def frozenUpperBranch (a d b : ℝ) : ℝ :=
  (a + d + Real.sqrt (frozenDiscriminant a d b)) / 2

def frozenLowerBranch (a d b : ℝ) : ℝ :=
  (a + d - Real.sqrt (frozenDiscriminant a d b)) / 2

theorem frozen_discriminant_nonnegative (a d b : ℝ) :
    0 ≤ frozenDiscriminant a d b := by
  unfold frozenDiscriminant
  positivity

/-- Both branch values satisfy the characteristic polynomial of the
reciprocal two-field symbol, including its off-diagonal coupling. -/
theorem frozen_upper_characteristic (a d b : ℝ) :
    (frozenUpperBranch a d b - a) *
      (frozenUpperBranch a d b - d) - b ^ 2 = 0 := by
  have hs := Real.sq_sqrt (frozen_discriminant_nonnegative a d b)
  dsimp [frozenUpperBranch, frozenDiscriminant] at hs ⊢
  nlinarith

theorem frozen_lower_characteristic (a d b : ℝ) :
    (frozenLowerBranch a d b - a) *
      (frozenLowerBranch a d b - d) - b ^ 2 = 0 := by
  have hs := Real.sq_sqrt (frozen_discriminant_nonnegative a d b)
  dsimp [frozenLowerBranch, frozenDiscriminant] at hs ⊢
  nlinarith

theorem frozen_branch_gap_at_least_diagonal (a d b : ℝ)
    (hdiag : 0 ≤ a - d) :
    a - d ≤ frozenUpperBranch a d b - frozenLowerBranch a d b := by
  have hsq : (a - d) ^ 2 ≤ frozenDiscriminant a d b := by
    unfold frozenDiscriminant
    nlinarith [sq_nonneg b]
  have hroot := Real.sqrt_le_sqrt hsq
  have hle : a - d ≤ Real.sqrt (frozenDiscriminant a d b) := by
    simpa only [Real.sqrt_sq hdiag] using hroot
  dsimp [frozenUpperBranch, frozenLowerBranch]
  linarith

/-- The local occupied slow-family frozen branches remain separated even
after retaining the reciprocal off-diagonal area coupling. -/
theorem slow_cosine_frozen_branch_gap
    (R : ℝ) (hR : 1 ≤ R) (i : Site) (L : ℝ)
    (hLlo : 0 ≤ L) (hLhi : L ≤ 1) :
    let x := slowCosineProfile R i ^ 2
    let q := supportedPopulation 100 (slowCosineProfile R) i
    let a := x + q + x * L / 361
    let d := q + C19Core.CoarseGraining.calibrationWell x +
      (1 + q / 361) * L
    let b := Real.sqrt q * slowCosineProfile R i * L / 361
    323 < frozenUpperBranch a d b - frozenLowerBranch a d b := by
  dsimp only
  have hdiag := slow_cosine_frozen_diagonal_gap R hR i L hLlo hLhi
  have hgap := frozen_branch_gap_at_least_diagonal
    (slowCosineProfile R i ^ 2 +
      supportedPopulation 100 (slowCosineProfile R) i +
      slowCosineProfile R i ^ 2 * L / 361)
    (supportedPopulation 100 (slowCosineProfile R) i +
      C19Core.CoarseGraining.calibrationWell (slowCosineProfile R i ^ 2) +
      (1 + supportedPopulation 100 (slowCosineProfile R) i / 361) * L)
    (Real.sqrt (supportedPopulation 100 (slowCosineProfile R) i) *
      slowCosineProfile R i * L / 361)
    (by linarith)
  exact lt_of_lt_of_le hdiag hgap

end
end LeanHamiltonJacobi
