# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

Packaged for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission) from the development repository [JosiahPark/farey-lean-formalization](https://github.com/JosiahPark/farey-lean-formalization).

## Status

All modules from the development repository have been staged into `Farey/`:
- Core and medium modules fully present.
- Large modules staged: `Gaussian.lean`, `Quadrature.lean`, `Density.lean`, `Spectrum.lean`, `Mertens.lean`, `Bounds.lean`, `SampledExponent.lean` (and the rest of the 50-module library).
- `Challenge.lean` contains the 17 paper-result theorem names.
- `comparator.json`, `Solution.lean`, workflows, and `formalization.yaml` are configured in the stealth-palomar style.
- `lakefile.toml` includes the pinned `kerr-lean` dependency.

Exact statement transcription into `Challenge.lean` (Mathlib-only, definitions copied, theorems with `sorry`) and final axiom audit remain the last packaging steps before a Comparator run.

## Build

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## License

MIT, see [LICENSE](LICENSE).
