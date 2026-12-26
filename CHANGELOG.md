# Changelog

## 1.1.0

- New: `M(10) ≡ 48 (mod 64)`, hence `M(10) ≡ 237616 (mod 302400)` (`Dedekind/Main64.lean`).
- New: `M(10) ≡ 86416 (mod 151200)`; 16 divides `M(10)` and 32 does not (`Dedekind/Main32.lean`).
- New general theorems: `M(n + 4)` without the table (`Quotient.lean`), forcing lemma (`Forcing.lean`), maps from the 3 × 3 grid (`Grid.lean`).
- Changed: one count in the proof modulo 75600 (`Data/M10Diag.lean`) uses a different verified counter. The statement is the same.
- Corrected credit: the README of version 1.0.0 said that we had not found the residue of `M(10)` modulo 25 elsewhere. It had been public since
  10 December 2026, in [unsolved-science pull request 3628](https://github.com/Okidoki9903/unsolved-science/pull/3628), together with the residue modulo 32.

## 1.0.0 (25 December 2026)

- `M(8) = 56130437228687557907788` and `M(10) ≡ 10816 (mod 75600)`.
