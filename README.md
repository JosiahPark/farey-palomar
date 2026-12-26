# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

This repository packages the proof library for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission).
Based on the development repository [JosiahPark/farey-lean-formalization](https://github.com/JosiahPark/farey-lean-formalization), which has all 17 paper results formalized (867 theorems, 50 modules).

## Progress

- Core skeleton and CI in place (stealth-palomar style).
- Initial modules ported: `Farey.lean`, `Discrepancy.lean`, `Sampling.lean`, `Zeros.lean`, `Nodes.lean` (partial).
- `lakefile.toml` updated with the pinned `kerr-lean` dependency for the nontrivial zero (B13).
- `Challenge.lean` lists the 17 paper result theorem names as placeholders.

Full port of the remaining ~45 modules (including large files such as `Gaussian.lean` ~141 KB, `Quadrature.lean` ~196 KB) and exact statement transcription into `Challenge.lean` (importing only Mathlib, with definitions copied) is in progress.

## Registered results

See `comparator.json` and `formalization.yaml`. The selected theorems are the 17 paper results.

## Build

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## License

MIT, see [LICENSE](LICENSE).
