import LeanHamiltonJacobiDerivation.LiveChiBackground

/-!
# Exact matter force on a spatially varying live regulator

The coefficient below is calculated from the unchanged full V3.7 force.
It is a necessary input to a variable-background phase analysis; no
Hamilton–Jacobi or continuum limit is asserted here.
-/

namespace LeanHamiltonJacobi

open LeanEinstein.Stage1.InfiniteDynamics
open Stage1Native

noncomputable section

abbrev Site := SharedAction.CubicSite

/-- Place an arbitrary matter configuration on an arbitrary regulator profile. -/
def matterOnChi (c u : Site → C3) : Field := ⟨u, c⟩

/-- The part of the exact matter gradient linear in the matter configuration. -/
def matterTangent (c u : Site → C3) (x : Site) : C3 :=
  c3Add (c3ScaleReal (density (c x)) (u x))
    (c3ScaleReal (2 / 19 ^ 2)
      (adj (c x) (lap (fun y => wedge (c y) (u y)) x)))

/-- The exact full matter gradient is its action-derived linear term plus
the onsite cubic remainder. This holds for every spatial regulator profile. -/
theorem matter_force_exact_split (c u : Site → C3) (x : Site) :
    gradP (matterOnChi c u) x =
      c3Add (matterTangent c u x)
        (c3ScaleReal (density (u x)) (u x)) := by
  funext j
  simp [gradP, matterGradient, matterOnChi, matterTangent,
    areaLap, W, c3Add, c3ScaleReal]
  push_cast
  ring

end
end LeanHamiltonJacobi
