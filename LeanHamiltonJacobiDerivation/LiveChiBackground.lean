import C19Core.Extensions.InfiniteDynamics

/-!
# A live spatial χ profile with no imposed matter wave

Any χ profile is admissible as initial data for the exact V3.7 centered
update. This module checks that the Ψ = 0 sector remains closed through the
same full two-field step. This is a live-background existence gate, not an
eikonal theorem or a claim of long-time smoothness.
-/

namespace LeanHamiltonJacobi

open LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native

noncomputable section

/-- The full native state with an arbitrary χ profile and zero matter field. -/
def chiOnly (c : SharedAction.CubicSite → C3) : Field :=
  ⟨fun _ => 0, c⟩

theorem chiOnly_area_zero (c : SharedAction.CubicSite → C3)
    (x : SharedAction.CubicSite) :
    W (chiOnly c) x = 0 := by
  funext j
  fin_cases j <;> simp [W, chiOnly, wedge]

theorem chiOnly_matter_gradient_zero (c : SharedAction.CubicSite → C3)
    (x : SharedAction.CubicSite) :
    gradP (chiOnly c) x = 0 := by
  have hW : W (chiOnly c) = fun _ => 0 := by
    funext y
    exact chiOnly_area_zero c y
  have hLap : areaLap (chiOnly c) x = 0 := by
    change lap (W (chiOnly c)) x = 0
    rw [hW]
    funext j
    simp [lap, scalarC19Laplacian]
  change matterGradient ((chiOnly c).psi x) ((chiOnly c).chi x)
    (areaLap (chiOnly c) x) = 0
  rw [hLap]
  funext j
  fin_cases j <;>
    simp [matterGradient, chiOnly, c3Add, c3ScaleReal, adj]

/-- The full exact step preserves Ψ = 0 while χ freely follows its own
nonlinear restoring and C19 spring dynamics. -/
theorem chiOnly_next_matter_zero (h : ℝ)
    (a b : SharedAction.CubicSite → C3) :
    (next h (chiOnly a) (chiOnly b)).psi = fun _ => 0 := by
  funext x j
  change 2 * (0 : ℂ) - 0 - (h : ℂ) ^ 2 *
    gradP (chiOnly b) x j = 0
  rw [chiOnly_matter_gradient_zero b x]
  simp

/-- The same update satisfies the canonical Euler–Lagrange step for every
input profile, including spatially varying profiles. -/
theorem chiOnly_native_step (h : ℝ)
    (a b : SharedAction.CubicSite → C3) :
    Step h (chiOnly a) (chiOnly b) (next h (chiOnly a) (chiOnly b)) :=
  next_step h (chiOnly a) (chiOnly b)

end
end LeanHamiltonJacobi
