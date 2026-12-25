# The eighth Dedekind number in Lean 4

`M(n)` is the number of monotone Boolean functions of `n` variables. It is also the number of antichains of subsets of an
`n`-element set. This repository contains Lean 4 proofs, on top of Mathlib, of

- **`M(8) = 56130437228687557907788`**, and
- **`M(10) ≡ 10816 (mod 75600)`**.

Both are proved from the definition. The first statement uses only Lean core and Mathlib definitions ([`Main.lean`](Main.lean)):

```lean
theorem dedekind_eight [Fintype {f : (Fin 8 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 8 → Bool) → Bool // Monotone f} = 56130437228687557907788
```

The value of `M(8)` is due to Wiedemann (1991); the formal proof is what is new here. To the best of our knowledge, `M(8)` has not
previously been formally verified in Lean or any other proof assistant; the largest previously verified value we are aware of is
`M(7)` (Fichte–Szeider, 2026).

## AI disclosure

The author proposed ideas, chose the directions and guided the work. An AI system (Claude, Anthropic) wrote the Lean code, worked out
the detailed arguments and proofs, did the computations and drafted the text. The code and the proofs have not been checked in full
by a human expert. The author takes full responsibility for the content.

The rebuilds, axiom counts and negative controls reported below were also run by the AI system.

## What is proved

| Statement | Theorem | File |
|---|---|---|
| `M(8)` as a number of monotone functions | `card_monotone_eight`, `natCard_monotone_eight` | `Dedekind/Main8.lean` |
| `M(8)` as a number of antichains | `card_antichain_eight` | `Dedekind/Main8.lean` |
| `M(10)` mod 75600, monotone functions | `card_monotone_ten_modEq`, `natCard_monotone_ten_modEq` | `Dedekind/Main10.lean` |
| `M(10)` mod 75600, antichains | `card_antichain_ten_modEq` | `Dedekind/Main10.lean` |
| `M(10)` ≡ 0 (mod 16), 16 (mod 27), 16 (mod 25), 1 (mod 7) | `main` in each file | `Dedekind/Data/M10mod16`, `M10mod27`, `M10mod25`, `M10mod7` |
| `M(7) = 2414682040998` | `Dedekind.M7_exact` | `Dedekind/Data/M7exact.lean` |
| Monotone maps from the 4-cube to any finite lattice, as a sum over one table | `Dedekind.Collapse.card_cube4` | `Dedekind/Collapse.lean` |
| The same for `M(n + 4)`, for every `n` | `Dedekind.Collapse.M_add_four` | `Dedekind/Collapse.lean` |

## What has to be trusted

There is no `sorry` and no `axiom` declaration. "Standard" means `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Standard axioms | `native_decide` steps |
|---|---|---|
| `card_monotone_eight`, `card_antichain_eight` | 3 | 19 |
| `card_monotone_ten_modEq`, `card_antichain_ten_modEq` | 3 | 167 |
| `Dedekind.M7_exact` | 3 | 1 |
| General theorems (`card_cube4`, `M_add_four`, `γ_eq_Gr`, `K_iso`, `Rep.term_eq`, `M_eq_antichains`, `Cert.sound`, ...) | 3 | 0 |

**Why `native_decide`.** The general theorems reduce a count over 2^256 candidate functions to finite checks that still take minutes of
compiled code, so we run them as compiled code instead of replaying them in Lean's kernel.

**What this means.** Each `native_decide` step adds one axiom, which says that a compiled program returned `true`. The numerical theorems
therefore trust, besides Lean's kernel, also Lean's compiler and runtime and the C compiler shipped with Lean. The library
`DedekindCompute` is precompiled to native code (`precompileModules`, `-O3`). The programs themselves are proved correct in Lean.
A kernel-only proof of the numerical results is not given here.

The Python scripts and JSON files in `gen/` only propose certificates. Nothing in them is trusted.

## Build

You need [elan](https://github.com/leanprover/elan); it installs Lean 4.33.0 by itself. Mathlib is pinned to v4.33.0.

```
lake exe cache get
lake build Dedekind.Main8     # M(8) only
lake lean Main.lean           # shows the statement's axioms
lake build                    # everything, including M(10) mod 75600
```

Measured with 4 cores and 15 GB of memory, with Mathlib taken from its cache:

| Target | Wall time | Notes |
|---|---|---|
| `Dedekind.Main8` | about 4 minutes | about 7 minutes of CPU time; the 8 numerical jobs take 29 to 67 seconds each |
| everything | about 22 to 25 minutes | up to about 5 GB; one count for `M(10)` alone takes 16 to 20 minutes |
| `Main.lean`, once `Dedekind.Main8` is built | about 4 seconds | the `Fintype` instance is only an argument; nothing is enumerated |

Further checks:

```
lake lean checks/AxiomsMain8.lean      # axioms of the M(8) theorems
lake lean checks/AxiomsMain10.lean     # axioms of the M(10) theorems
lake lean checks/AxiomsM8.lean         # axioms of the general theorems behind M(8)
lake lean checks/AxiomsM10.lean        # number of native_decide steps, M(10) and M(7)
lake lean checks/NegativeM8.lean       # wrong value, wrong weight, missing class: refused
lake lean checks/NegativeCert.lean     # wrong residue, missing subgroup, wrong weight: refused
```

## How the proof of `M(8)` works

1. A monotone function of `n + 4` variables is a monotone map from the 4-cube to the lattice `L` of monotone functions of `n` variables.
   Jäkel's formula counts these maps by a sum over intervals `[x, y]` of `L` and six more variables (`Collapse.lean`).
2. The matrix products in that formula can all be read from one table per interval, which leaves four variables (`γ_eq_Gr`, `J_eq_K`).
   This is a short regrouping that holds in every finite lattice.
3. For `n = 4`, `L` has 168 elements. Coordinate permutations and duality sort its intervals into 325 classes (`Lat4.lean`, `M8exact.lean`).
4. A compiled program computes one interval term. It is proved to equal the mathematical definition (`Rep.term_eq`, `GramCorrect.lean`).
5. The 325 values are checked in 8 independent files (`Data/M8job0` to `M8job7`) and added up (`Data/M8exact.lean`).

The residues of `M(10)` use another route. A `p`-group acts on the monotone functions, and orbits of size at least `p^k` do not matter
modulo `p^k`, so `M(10)` mod `p^k` is a weighted sum of fixed-point counts of large subgroups (`Orbit`, `Family`, `Sylow`, `Count`, `Sym`).

See [FAQ.md](FAQ.md) for the relation to other methods, scaling and speed.

## Related work

Fichte and Szeider's [count-catcher](https://github.com/leansolving/count-catcher) proves `M(7)` in Lean from a model counting certificate.
Their paper reports that `M(8)` was out of reach for the model counter d4 in their probes. Their repository also contains work aimed at `M(8)`:
`DedekindCorner.lean` proves a decomposition of `M(n + 2)` into symmetry classes, and the accompanying scripts describe a run for `M(8)`. In the
public version we looked at (commit d2f6db1, 21 October 2026) we found no finished theorem for `M(8)`. Their route and ours are different, and
none of their code is used here.

## Credits

- **The value of M(8):** D. Wiedemann, *A computation of the eighth Dedekind number*, Order 8 (1991), 5–6,
  [doi:10.1007/BF00385808](https://doi.org/10.1007/BF00385808).
- **The formula for `M(n + 4)`:** C. Jäkel, *A computation of the ninth Dedekind number*,
  [arXiv:2304.00895](https://arxiv.org/abs/2304.00895), Theorems 7 and 8.
- **Closest earlier idea we know to the shared table:** R. Fidytek, A. W. Mostowski, R. Somla, A. Szepietowski, *Algorithms counting monotone
  Boolean functions*, Inform. Process. Lett. 79 (2001), 203–209, [doi:10.1016/S0020-0190(00)00230-1](https://doi.org/10.1016/S0020-0190%2800%2900230-1), Algorithm 3.
- **General splitting of `n + k` variables:** P. De Causmaecker, S. De Wannemacker, *On the number of antichains of sets in a finite universe*,
  [arXiv:1407.4288](https://arxiv.org/abs/1407.4288) (2014), Theorem 6.9.
- **Formal proof of M(7):** J. K. Fichte, S. Szeider, *count-catcher: Lean Theorems from Model Counting Certificates*,
  [arXiv:2610.36196](https://arxiv.org/abs/2610.36196). It also uses compiled evaluation. See "Related work" below.
- **Residues of M(10):** mod 16 and mod 27, and the weighted small-orbit method, were published by C. D. Long,
  [order-theory/dedekind](https://github.com/long-mathematics/order-theory/tree/main/dedekind) (8 December 2026); mod 27 first by GitHub user calgulbenkian,
  [V3R1T4S pull request 1166](https://github.com/elder-plinius/V3R1T4S/pull/1166) (November 2026); mod 5 and mod 7 by B. Pawelski, A. Szepietowski
  and B. Szepietowski, *Congruences for Dedekind numbers*, [arXiv:2611.13887](https://arxiv.org/abs/2611.13887). We did not find the residue mod 25
  elsewhere. All are proved here from the definition; none is taken from these sources.
- **Vanishing lemma** (`LemmaZ.lean`, untwisted case): P. J. Cameron, P. Frankl, W. M. Kantor, *Intersecting families of finite sets and
  fixed-point-free 2-elements*, European J. Combin. 10 (1989), 149–160, who credit Isbell.
- **The definition of `M`** agrees with the one in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
- [Mathlib](https://github.com/leanprover-community/mathlib4) and Lean 4.

The search for earlier formal proofs, in December 2026, used AI-assisted searches of the web, of GitHub and of the public channels of the Lean Zulip.
Open GitHub pull requests and the Archive of Formal Proofs were not searched directly. Corrections are welcome: please open an issue.

## License and citation

Apache License 2.0, see [LICENSE](LICENSE). To cite, see [CITATION.cff](CITATION.cff).
