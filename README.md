# Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary: Palomar edition

Lean 4 / Mathlib formalization of

> Josiah Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary* (arXiv:2612.25953v1, 16 December 2026).

This repository is packaged for the [Palomar registry](https://github.com/PalomarRegistry/PalomarSubmission).

## Current submission candidate

**Commit SHA:** `613fe101b8ba9c729faa021c74fb631f3759da64`

Palomar full preflight has been dispatched on this commit:
https://github.com/JosiahPark/farey-palomar/actions/runs/51979857306

## Palomar submission checklist

- [x] Full library modules present in `Farey/`
- [x] `Challenge.lean` (statements)
- [x] `Solution.lean` (re-exports + axiom audit)
- [x] `comparator.json`
- [x] `formalization.yaml`
- [x] `LICENSE` (MIT)
- [x] `lean-toolchain` + `lakefile.toml`
- [x] `.github/workflows/palomar-preflight.yml`
- [x] Preflight dispatched

## Notes

Challenge.lean still contains some definition stubs. The preflight will report whether the full Comparator check passes. Local `lake build` is recommended before final intake.

## License

MIT, see [LICENSE](LICENSE).
