# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

Packaged for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission) from [JosiahPark/farey-lean-formalization](https://github.com/JosiahPark/farey-lean-formalization).

## Status

- Full module tree staged in `Farey/`.
- `Challenge.lean` now contains transcribed statements (with `sorry`) for the key paper results, including real statements for Lemma 2.1, Theorem 3.1, Lemma 4.1, Theorem 4.3, Corollary 4.4, Lemma 7.2, and Theorem 7.3.
- Remaining statements are placeholders ready for the same treatment.
- `comparator.json`, `Solution.lean`, workflows, and `formalization.yaml` are configured.

Final steps: complete definition copies in Challenge.lean, replace remaining placeholders, and run the Comparator / axiom audit.

## Build

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## License

MIT, see [LICENSE](LICENSE).
