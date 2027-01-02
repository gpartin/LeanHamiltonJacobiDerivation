# Hamilton–Jacobi derivation plan

## Finish line and red-team preflight

Requested finish line: starting with the unchanged canonical V3.7 action and centered two-field update, derive an eikonal/Hamilton–Jacobi phase relation for a controlled slowly varying background in the long-wave limit. State precisely which wave branch, observer scale, and approximation are proved. A phase equation on a uniform background is an intermediate result.

Pass gates: (1) exact action-to-symbol handoff; (2) controlled long-wave symbol; (3) an exact or rigorously approximated live occupied background with a variable coefficient; (4) a phase expansion of the native tangent with a uniform residual bound; (5) a continuum characteristic equation whose coefficients are inherited from the action; (6) a characteristic-flow theorem and a sector-specific red-team audit. A full physical-geodesic claim additionally needs an operational clock and ruler and a packet-propagation theorem.

Disallowed mechanisms: supplying an arbitrary refractive index, continuum metric, mass profile, ray force, WKB dispersion, or background that does not satisfy the native dynamics; asserting a varying-background law from homogeneous frozen coefficients; treating a formal leading-order cancellation as convergence of exact solutions.

Planned mechanisms: reuse C19Core's native C19 symbol and occupied exact histories; derive local tangent coefficients from the same action; quantify slow variation and phase residuals; compare the resulting principal symbol with the target equation only at the end.

Claim boundary: a conditional phase law does not prove wave-packet motion, source formation, empirical gravity, or geodesics. Record any failed gate without changing the action or relabeling the result.

## Provider map

- C19Core, pinned in `lakefile.toml`: native action, C19 stencil and second moment, coupled update, exact occupied histories, and long-wave estimates. Confirm exact declarations in a compiled consumer before claiming reuse.
- At C19Core `0604380407f4bf6806e378802ae226bcc0826383`, `LeanEinstein.FlatClock.flat_rotating_step_iff` characterizes a potentially nonuniform occupied rotating history by one exact radial balance equation, and `LeanEinstein.Stage1.incident_is_native` identifies its site potential with the canonical one. `OccupiedProfileBalance` applies these declarations to a solved occupation profile; positivity and time-band hypotheses are still required for that constructed family.
- LeanGravityDerivation at `ff9d52eeabd5286ad3f4b97b7c917200ec4720cb` provides `LeanEinstein.FlatClock.RunningBody.fixed_bath_body`, a concrete exact nonuniform occupied χ profile with a far-field limit. `LiveOccupiedProfile` transports its full Euler certificate to the canonical C19Core incident potential. Its radial branch is a background, not a phase or ray theorem.
- LeanWeakForceDerivation at workspace pin `d8ba2dafd24b23e7330913f88e50cec123049497` proves an invariant transverse direction on an exact occupied spatial wave. That wave has constant field density and does not supply the nonuniform local rate needed here. Its first-order χ leakage counterexamples rule out transplanting the free Dirac readout wholesale to a generic occupied background.
- LeanMetricDerivation `LeanMetric.Optical`/`OpticalBridge`: homogeneous occupied characteristic polynomial and local optical tensor under stated inputs. Comparison/provider candidate, not a proof for a variable live background.
- LeanDiracDerivation: free linearized massive branch and native mass shell. Comparison/provider candidate for a separate massive phase gate; do not silently import a different Core pin.
- Historical `LfmPaper45/Derivations/Gov01EikonalRayAlgebra.lean`: inspect as a versioned older calculation only. It does not establish this V3.7 result.
- Pinned Mathlib and reviewed LeanPool/TauCeti sources: inspect actual declarations and assumptions through C19Workspace discovery before any import.

## Stages

1. **Native symbol.** Apply the current C19Core theorem to obtain the exact spatial Fourier stiffness and its derived isotropic second moment. Verify an actual consumer import.
2. **Uniform phase gate.** Derive the native centered dispersion relation for a specified exact occupied history; prove its resolved long-wave phase equation with explicit time and lattice scales.
3. **Variable background gate.** Obtain a live, spatially varying Ψ–χ history or a controlled family of exact histories and the corresponding two-field tangent. Record which coefficients truly vary and a nontrivial witness.
4. **Eikonal residual.** Insert an amplitude-phase perturbation into that tangent and bound the remainder as wavelength and background-variation scales separate. Prove the leading characteristic equation only when the residual tends to zero.
5. **Hamilton–Jacobi and rays.** State the resulting Hamiltonian without fitted coefficients, derive the phase law and its characteristic equations, and check agreement with the already derived homogeneous branch.
6. **Interpretation and audit.** Compare massless and massive sectors only where justified. Red team all assumptions, theorem statements, imported facts, and scope; verify every Lean module and dependency audit before publication or LeanPool preparation.

## Current status

Stages 1 and 2 pass within their stated uniform-background scope on owner main at `aebe997f8336745f3b76f07878b929f73d66cee8`. Stage 2 reuses the pinned Dirac provider; it is an application and compatibility check, not a new derivation of the uniform dispersion. The Stage 3 subgate `LiveChiBackground` passes at research commit `fed2bd8105b88abb17c12b181422c2b6f07faf93` ([hosted build and axiom audit](https://github.com/gpartin/LeanHamiltonJacobiDerivation/actions/runs/53221127667)): Ψ = 0 is preserved by one exact full two-field step for arbitrary spatial χ profiles. This does not supply a nonzero Ψ background, a controlled slowly varying history, or its tangent. Stages 3–6 remain open.

The local guarded build is blocked because the shared C19Core checkout currently sits at a different revision from this project's reviewed `8a93eee2` pin. It has not been switched or reset; hosted CI verifies the exact published source instead.
