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
- LeanWeakForceDerivation at workspace pin `d8ba2dafd24b23e7330913f88e50cec123049497` provides `full_vectorForce_hasDerivAt`, the complete two-field and C19-channel force tangent in the LeanDirac representation. `OccupiedFullTangent` maps the gravity body's field values and geometry into that representation and applies the derivative theorem there. The two representations' force formulas have **not** yet been proved equal, so this does not establish a tangent for the exact gravity evolution. The provider's first-order χ leakage counterexamples also rule out transplanting the free Dirac readout wholesale to a generic occupied background.
- LeanFluidComponentsDerivation at local revision `979b929bf2` contains `FluidComponents.slow_phase_native_force_residual`, an exact action-derived bound for slowly varying χ phase on a polarized carrier. Its result is a *single matter-force component* with amplitude hypotheses; it does not prove a full coupled eikonal residual, characteristic equation, or time-uniform convergence on the screened body. `WhithamPhaseObstruction.occupied_one_phase_coercivity_obstruction` also shows that an energy stability argument cannot quotient only the matter phase while χ remains occupied. These are reuse candidates and a stability warning, respectively, not closure of Stage 4.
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

Stages 1 and 2 pass within their stated uniform-background scope on owner main at `d8590f8`. Stage 2 reuses the pinned Dirac provider; it is an application and compatibility check, not a new derivation of the uniform dispersion. The Stage 3 χ-only invariant-sector subgate passed at `fed2bd8`, but was insufficient to model an occupied universe.

The Stage 3 research branch imports an exact, nonuniform, Ψ-occupied history from the pinned Gravity provider. It also applies the WeakForce two-field tangent theorem to an explicit *translation of the history's field and geometry data*. The representations' force equality remains unproved, so the tangent is not yet attached to the exact evolved history. `VariableStencilResidual` proves the exact C19 neighbor correction omitted by a pointwise frozen-coefficient approximation and bounds it by maximum link variation and transported amplitude. `screened_body_uniform_small_source` proves that this fixed-width family's χ deviation tends uniformly to zero as source population tends to zero. The build and axiom audit for these facts passed on [hosted run 53230532801](https://github.com/gpartin/LeanHamiltonJacobiDerivation/actions/runs/53230532801) at `969ef2f`. Stage 3 remains open at the force-representation bridge, and Stages 4–6 remain open.

**RCA of the remaining gap.** First prove that the gravity and WeakForce native force representations agree after the explicit field/geometry conversion, or derive the full tangent directly in the gravity representation. The imported gravity history then supplies a fixed native lattice profile, not a family at fixed measured physical scale with a background-variation length separated from a wavelength. The full tangent has time-dependent coefficients from the rotating occupied Ψ field and coupled χ response. A scalar optical polynomial evaluated pointwise would discard these terms. Stage 4 therefore requires an action-derived amplitude/phase ansatz for *both* perturbation fields, a uniform residual estimate through the centered update on a controlled family of live profiles, and a stability estimate respecting both field phases. Stage 5 cannot infer a Hamilton–Jacobi flow until that residual tends to zero. No equation change or fitted optical law is authorized by this failure.

Local guarded preflight for the research branch rejects its dependency configuration against the currently approved Workspace owner pin. The shared Core checkout is preserved; exact owner source is verified by hosted CI pending registry reconciliation.
