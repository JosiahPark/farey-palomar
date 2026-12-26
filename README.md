# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

Packaged for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission) from [JosiahPark/farey-lean-formalization](https://github.com/JosiahPark/farey-lean-formalization).

## Status

- Full module tree staged in `Farey/`.
- `Challenge.lean` contains transcribed statements (with `sorry`) for:
  - Equation 1.1 (`equation_1_1` / transport formula)
  - Lemma 2.1
  - Theorem 3.1
  - Lemma 4.1
  - Theorem 4.3
  - Corollary 4.4
  - Theorem 5.1 core (`mertens_transfer_of_profile`)
  - Lemma 7.2
  - Theorem 7.3
- Remaining results are named placeholders.
- `comparator.json`, `Solution.lean`, workflows, and `formalization.yaml` are configured in the stealth-palomar style.

Final mechanical steps: complete remaining definition copies and placeholder theorems in `Challenge.lean`, then run `lake build` + `lake comparator --config comparator.json` and the axiom audit.

## Build

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## License

MIT, see [LICENSE](LICENSE).
