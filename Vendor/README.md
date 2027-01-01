# Vendored Lean files

Item B13 (a nontrivial zero of ζ, `Farey/Zeros.lean`) uses the proof in
[QuantQJ/kerr-zeta-lean](https://github.com/QuantQJ/kerr-zeta-lean) that ζ has a zero 1/2 + iγ with
14 ≤ γ < 15. That proof does not assume the Riemann hypothesis: two kernel-checked disc
evaluations of ζ at heights 13 and 15, the polar form of Γℝ(1/2 + it) and the intermediate value
theorem.

The six Lean files here use revision
[`eb8068849a949065904ad43adb88532ca9bd9e76`](https://github.com/QuantQJ/kerr-zeta-lean/tree/eb8068849a949065904ad43adb88532ca9bd9e76).
All six now have Lean module headers, public imports and exposed definitions.
The four files under `Kerr/` follow the same paths upstream. They supply
the transitive dependencies of the two adaptations from the
[development tree](https://github.com/JosiahPark/farey-lean-formalization/tree/735e2e16386b0e00e370ca1be314b297f6de32b49057e1ef33716bfdb0f2ba9f/Vendor).
That repository uses Git's SHA-256 object format, so its full commit IDs have 64 digits.
Only Mathlib is a direct Lake dependency. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

| File | Source at that commit | Changes |
| --- | --- | --- |
| `FareyVendor/GammaArg.lean` | `unconditional/Kerr/Zeta/GammaArg.lean`, itself sections B and E of `Kerr/Zeta/RiemannVonMangoldt.lean` | The proof of `hasDerivAt_arctanPrim` is the one in `Kerr/Zeta/RiemannVonMangoldt.lean`, so the body matches the Lean 4.35 file line for line. Licence header added. |
| `FareyVendor/FirstZero.lean` | `unconditional/Kerr/Zeta/FirstZero.lean` | Imports `FareyVendor.GammaArg` instead of `Kerr.Zeta.GammaArg`. Licence header added. |

`Kerr.FirstZero.exists_zero` does not use the Riemann hypothesis; `exists_first_zero` in the same
file takes it as a hypothesis and is not used here. The audit covers these files through
`#print axioms` for the theorems of `Farey/Zeros.lean`, which depend on them.

Copyright 2025-2026 James C. Kerr (QuantQJ), licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). From kerr-zeta-lean's `NOTICE`: it is built on
Mathlib (Apache-2.0), and its `Kerr/PNT` files are copied from PrimeNumberTheoremAnd (Apache-2.0);
those files are not used by the modules above.
