# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

This repository is packaged for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission).

## Palomar submission checklist

- [x] `Challenge.lean` (statements, Mathlib only)
- [x] `Solution.lean` (re-exports + axiom audit)
- [x] `comparator.json`
- [x] `formalization.yaml` (schema v0.4)
- [x] `LICENSE` (MIT)
- [x] `lean-toolchain` + `lakefile.toml`
- [x] `.github/workflows/palomar-preflight.yml` (pinned official pipeline)
- [x] `.github/workflows/lean.yml`

## How to run the preflight

1. Confirm the exact commit SHA you will submit.
2. Go to Actions → Palomar full preflight → Run workflow.
3. Select the authorization relationship.
4. Wait for the mechanical check (Comparator + nanoda + metadata).

Local verification (not sufficient for intake):

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## Status

Key modules from the development repository are present. Remaining modules and final definition transcription in `Challenge.lean` should be completed before the preflight is expected to pass.

## License

MIT, see [LICENSE](LICENSE).
