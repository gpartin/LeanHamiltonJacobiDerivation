# LeanHamiltonJacobiDerivation

Lean research on whether the canonical V3.7 / Paper 45 v40.5 C19 two-field action yields a Hamilton–Jacobi phase law. The starting point is the exact action and centered update imported from a pinned C19Core revision.

The first target is the long-wave eikonal relation for an action-derived linear wave branch. The main research gate is harder: identify a slowly varying **exact or controlled live** Ψ–χ background, derive its local characteristic coefficients from the two-field update, and prove a phase law with those coefficients. The familiar Hamilton–Jacobi equation is the comparison target, not an assumption inserted into the lattice.

The [proof plan](docs/PROOF_PLAN.md) names each gate and its claim boundary. Passing the uniform-background dispersion gate alone will not be presented as a varying-background Hamilton–Jacobi derivation or a proof of geodesic motion.
The [red-team review](docs/RED_TEAM.md) records the first failed implication and the scope of the passing gates.

The first two gates now compile at owner commit `09c9137ce338e851870f2d58fd03484950c0c2ba`: the native symbol and its fourth-order error bound are linked to the action-Hessian rate, and the exact centered uniform-phase result is applied from the pinned Dirac proof. [Hosted build and theorem-axiom audit](https://github.com/gpartin/LeanHamiltonJacobiDerivation/actions/runs/53217717329) passed. The variable-background gate remains open.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)
Lean formalization of the Hamilton–Jacobi and eikonal limits of the canonical C19 two-field lattice action.
