# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

This repository packages the proof library for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission).
The library is based on the development repository
[JosiahPark/farey-lean-formalization](https://github.com/JosiahPark/farey-lean-formalization).

## Registered results

`comparator.json` selects the main paper results, re-exported by `Solution.lean` and stated independently
in `Challenge.lean` (statements to be transcribed from the development repository).

All are proved with only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
`Solution.lean` fails the build otherwise.

## Layout

| Path | Contents |
| --- | --- |
| `Farey/` | The proof library (ported from the development repository) |
| `Challenge.lean` | The statements of record |
| `Solution.lean` | Re-exports the selected proofs and checks their axioms at compile time |
| `comparator.json` | The Comparator configuration |
| `formalization.yaml` | Authorship, sources, and alignment |
| `.github/workflows/` | Lean build and Palomar preflight |

## Build and check

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## License

MIT, see [LICENSE](LICENSE).

## Status

Skeleton in the style of [stealth-palomar](https://github.com/JosiahPark/stealth-palomar). Full port of the library and Challenge transcription in progress.
