# LeanHamiltonJacobiDerivation

Lean research on whether the canonical V3.7 / Paper 45 v40.5 C19 two-field action yields a Hamilton–Jacobi phase law. The starting point is the exact action and centered update imported from a pinned C19Core revision.

The first target is the long-wave eikonal relation for an action-derived linear wave branch. The main research gate is harder: identify a slowly varying **exact or controlled live** Ψ–χ background, derive its local characteristic coefficients from the two-field update, and prove a phase law with those coefficients. The familiar Hamilton–Jacobi equation is the comparison target, not an assumption inserted into the lattice.

The [proof plan](docs/PROOF_PLAN.md) names each gate and its claim boundary. Passing the uniform-background dispersion gate alone will not be presented as a varying-background Hamilton–Jacobi derivation or a proof of geodesic motion.
The [red-team review](docs/RED_TEAM.md) records the first failed implication and the scope of the passing gates.

The first two gates are on main at `d8590f8`: the native symbol and its fourth-order error bound are linked to the action-Hessian rate, and the exact centered uniform-phase result is applied from the pinned Dirac proof. [Research PR #3](https://github.com/gpartin/LeanHamiltonJacobiDerivation/pull/3) now proves an exact nonuniform occupied history, a slowly varying exact occupied family, equality of the Dirac-side and gravity-side native forces, and the full two-field force derivative on that live background. It also bounds one action-derived spatial coefficient correction by `6U/R`; the [hosted Lean build and axiom audit](https://github.com/gpartin/LeanHamiltonJacobiDerivation/actions/runs/53237929033) passed at `fdf24a4`. The full coupled phase residual, stable branch selection, and varying-background Hamilton–Jacobi law remain unproved. The PR remains draft research.

The research branch also proves both reciprocal transverse force rows and their frozen two-channel mode symbol, with [hosted Lean build and axiom audit](https://github.com/gpartin/LeanHamiltonJacobiDerivation/actions/runs/53242052800) green at `ef1a7d9`. This identifies the action-derived mixing and the separate χ spring. The exact occupied background rotates with different local matter and regulator rates, so this frozen symbol remains a diagnostic pending a live co-rotating phase and stability theorem.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
Lean formalization of the Hamilton–Jacobi and eikonal limits of the canonical C19 two-field lattice action.
