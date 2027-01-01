# Farey discrepancy and sparse sampling

This is the Palomar verification package for Josiah Park’s [Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary](https://arxiv.org/abs/2612.25953v1). The comparison covers **30 declarations across 17 source labels**. Several labels require more than one declaration.

[Challenge.lean](Challenge.lean) imports only Mathlib. Its 84 definitions and abbreviations have explicit values, including the natural-number cutoff H. Finiteness of the truncated set of ordinates is itself a compared theorem. Only the 30 theorem proofs designated in [comparator.json](comparator.json) are left for comparison. [Solution.lean](Solution.lean) restates the same interface in `FareyStatement`, applies each original `Farey` proof and audits all 30 transitive axiom sets against `propext`, `Classical.choice` and `Quot.sound`.

The table links to the original proofs. For each name `n` the corresponding comparison target is `FareyStatement.n`. The separate namespace lets Lean check the original proof against the complete statement in the same Mathlib context as the independent Challenge.

## What the declarations establish

The equivalences leave RH and weak Mertens open. The transfer and spectral arguments retain the external estimates as theorem premises. A kernel axiom check does not discharge those premises. The stronger Vinogradov–Korobov estimate and separate proofs of the cited bounds remain outside this comparison.

| Source | Declarations in `Farey` | Scope and premises |
| --- | --- | --- |
| Equation 1.1 | [`transport_formula`](Farey/Transport.lean) | Minimum quadratic cost over split Borel plans on the uniform cells, for positive order. The proof does not identify every joint-measure formulation with this encoding. |
| Equation 1.2 | [`sobolev_eq_transport`](Farey/Sobolev.lean) | Attained worst-case error for absolutely continuous functions with derivative energy at most one, using the same transport plans. |
| Lemma 2.1 | [`lemma_2_1`](Farey/Parseval.lean) | The two finite identities for positive order, with the endpoint 1 included and 0 omitted. |
| Lemma 2.2 | [`laplace_singular_at_abscissa`](Farey/Landau.lean), [`laplace_abscissa_le_of_regular`](Farey/Landau.lean), [`sampled_singular_at_abscissa`](Farey/Landau.lean), [`mellin_singular_at_abscissa`](Farey/Landau.lean) | Singularity at a finite abscissa for nonpositive exponents and a positive measure, the regular-continuation bound, and the weighted-series and Mellin singularity forms. |
| Theorem 3.1 | [`theorem_3_1`](Farey/GrowthNearOne.lean) | Reconstruction for K ≥ 0 and log X ≥ 1 via the proved Mertens decay. The stronger Vinogradov–Korobov estimate is unnecessary here. |
| Lemma 4.1 | [`lemma_4_1`](Farey/Quadrature.lean), [`lemma_4_1_unique`](Farey/Quadrature.lean) | Existence and uniqueness of the holomorphic continuation with the stated measurability, growth and mesh hypotheses. |
| Lemma 4.2 | [`local_reciprocal`](Farey/Reciprocal.lean), [`local_reciprocal_theta_unconditional`](Farey/Zeros.lean) | The general reciprocal estimate assumes a zero-free half-plane. Its specialization at Θ uses the proved nonemptiness of the zero set. |
| Theorem 4.3 | [`theorem_4_3`](Farey/SampledExponent.lean) | Exact limsup for K ≥ 0 and 0 < a ≤ (9π²)^(1/3). It does not determine Θ. |
| Corollary 4.4 | [`corollary_4_4`](Farey/SampledExponent.lean), [`corollary_4_4_violations`](Farey/SampledExponent.lean) | RH equivalence and arbitrarily late violations if RH fails. Neither direction decides RH. |
| Theorem 5.1 | [`mertens_transfer_of_profile`](Farey/Bounds.lean), [`mertens_transfer_balazard`](Farey/Bounds.lean), [`mertens_transfer_bfh`](Farey/Bounds.lean) | RH plus the displayed Mertens inequality and profile conditions. Each specialized transfer retains its own Mertens inequality. The precise powers are those in `balazardEnvelope` and `bfhEnvelope`. |
| Theorem 5.2 | [`abs_smoothV_div_sqrt_le_of_rh`](Farey/Bounds.lean), [`abs_quadJ_le_exp_of_rh`](Farey/Bounds.lean) | RH implies the normalized smoothed bound and the exponential estimate for J. |
| Corollary 5.3 | [`abs_quadJ_explicit_cutoff_of_rh`](Farey/Bounds.lean) | RH implies the explicit cutoff bound for log X ≥ 2 × 10⁷. |
| Theorem 6.1 | [`inertSmooth_le_exp_of_grh`](Farey/InertZeros.lean), [`inert_family_average_le_exp_of_grh`](Farey/InertZeros.lean) | Dirichlet GRH implies the individual and finite-family estimates for prime powers and primes, with the stated modulus and prime restrictions. The family may be empty. Lean sets 0⁻¹ = 0, so both averages are then 0 by convention. The ordinary mean is the nonempty case. |
| Theorem 7.1 | [`weak_mertens_iff_farey_integral`](Farey/MeanSquare.lean), [`weak_farey_integral_iff_dyadic`](Farey/MeanSquare.lean) | Two equivalences link the weak Mertens integral, the Farey integral and the dyadic bound. No estimate is established in isolation. |
| Lemma 7.2 | [`finite_ordinates`](Farey/Spectrum.lean), [`lemma_7_2`](Farey/Spectrum.lean) | `NegativeMoment C`, `SimpleZeros`, `WeakMeanSquare mertensReal` and `SpectralApprox uMertens ngPoly` imply the limit and its positivity. |
| Theorem 7.3 | [`theorem_7_3`](Farey/Density.lean), [`theorem_7_3_exceptional`](Farey/Density.lean) | The same four premises give positivity and the dyadic, density and sum limits. The exceptional-set statement omits simplicity. |
| Corollary 7.4 | [`corollary_7_4`](Farey/Applications.lean) | `NegativeMoment C`, `WeakMeanSquare mertensReal`, `MertensPointwise` and `SpectralApprox uMertens ngPoly` give the two pointwise bounds and the eventual lower bound. |

Here `SimpleZeros` concerns the zeros on the critical line. The two Ng inputs are the weak mean-square bound (7.7) and the spectral approximation (7.8). The proof of Corollary 7.4 also requires the pointwise input. The table describes the exact Lean formulations. Mathematical fidelity remains subject to review.

## Verification

Check [Lean and Comparator](https://github.com/JosiahPark/farey-palomar/actions/workflows/lean.yml) and [full Palomar preflight](https://github.com/JosiahPark/farey-palomar/actions/workflows/palomar-preflight.yml) for the **same commit**. A passing development build or a dispatched job alone gives no submission verdict. Full preflight is predictive and does not register the work.

Use Lean and Mathlib v4.35.0 with the committed manifest. On Linux with Elan and bubblewrap available, run

```sh
python3 verification/check.py
lake exe cache get
lake build
lake comparator --config comparator.json
```

For full preflight use the manual workflow with the maintainer’s actual relationship, or fast-forward the dedicated `palomar-preflight` branch as the repository owner. The workflow pins the verifier and uses the standard profile. Inspect the resulting report before intake.

## Provenance

The proofs come from [the audited development revision](https://github.com/JosiahPark/farey-lean-formalization/tree/735e2e16386b0e00e370ca1be314b297f6de32b49057e1ef33716bfdb0f2ba9f) with Lean module headers, public imports and exposed definitions. The exact commit is `735e2e16386b0e00e370ca1be314b297f6de32b49057e1ef33716bfdb0f2ba9f`. The development repository uses Git’s SHA-256 object format, so this 64-digit ID is the full commit ID and no 40-digit SHA-1 ID exists for it. The first-zero proof and its four supporting modules are included under [Vendor](Vendor/README.md). This avoids a dependency on a legacy module layout. See [formalization.yaml](formalization.yaml) for attribution and alignment.

The Farey code is [MIT licensed](LICENSE). The vendored Kerr code retains its [Apache-2.0 license](Vendor/LICENSE) and [notice](Vendor/NOTICE).
