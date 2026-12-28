# Dedekind numbers in Lean 4: M(8) exactly, M(10) modulo 1814400

`M(n)` is the number of monotone Boolean functions of `n` variables. It is also the number of antichains of subsets of an
`n`-element set. This repository contains Lean 4 proofs, on top of Mathlib, of

- **`M(8) = 56130437228687557907788`**, and
- **`M(10) ≡ 48 (mod 128)`** and **`M(10) ≡ 16 (mod 81)`**, and with them **`M(10) ≡ 842416 (mod 1814400)`**, where 1814400 = 2^7 · 3^4 · 5^2 · 7.

All are proved from the definition. The exact value of `M(10)` is not known. The statements use only Lean core and Mathlib definitions, for example
([`Main.lean`](Main.lean) and [`Dedekind/Main1814400.lean`](Dedekind/Main1814400.lean)):

```lean
theorem dedekind_eight [Fintype {f : (Fin 8 → Bool) → Bool // Monotone f}] :
    Fintype.card {f : (Fin 8 → Bool) → Bool // Monotone f} = 56130437228687557907788

theorem natCard_monotone_ten_modEq_1814400 :
    Nat.card {f : (Fin 10 → Bool) → Bool // Monotone f} ≡ 842416 [MOD 1814400]
```

The value of `M(8)` is due to Wiedemann (1991); the formal proof is what is new here. To the best of our knowledge, `M(8)` has not
previously been formally verified in Lean or any other proof assistant; the largest previously verified value we are aware of is
`M(7)` (Fichte–Szeider, 2026).

For `M(10)` modulo 64 (version 1.1.0), 128 and 81, we are not aware of an earlier statement by others. The residues modulo 16, 27, 25, 32
and 7 were public before; see [Credits](#credits). For the earlier versions see [CHANGELOG.md](CHANGELOG.md).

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
| `M(10)` ≡ 842416 (mod 1814400), monotone functions | `card_monotone_ten_modEq_1814400`, `natCard_monotone_ten_modEq_1814400` | `Dedekind/Main1814400.lean` |
| `M(10)` ≡ 842416 (mod 1814400), antichains | `card_antichain_ten_modEq_1814400` | `Dedekind/Main1814400.lean` |
| `M(10)` ≡ 48 (mod 128) | `natCard_monotone_ten_modEq_128` | `Dedekind/Main128.lean` |
| `M(10)` ≡ 237616 (mod 604800) | `natCard_monotone_ten_modEq_604800` and two more forms | `Dedekind/Main128.lean` |
| `M(10)` ≡ 16 (mod 81) | `natCard_monotone_ten_modEq_81` | `Dedekind/Main81.lean` |
| `M(10)` ≡ 48 (mod 64) | `natCard_monotone_ten_modEq_64` | `Dedekind/Main64.lean` |
| `M(10)` ≡ 237616 (mod 302400), monotone functions | `card_monotone_ten_modEq_302400`, `natCard_monotone_ten_modEq_302400` | `Dedekind/Main64.lean` |
| `M(10)` ≡ 237616 (mod 302400), antichains | `card_antichain_ten_modEq_302400` | `Dedekind/Main64.lean` |
| `M(10)` ≡ 86416 (mod 151200) | `natCard_monotone_ten_modEq_151200` and two more forms | `Dedekind/Main32.lean` |
| 16 divides `M(10)` and 32 does not | `natCard_monotone_ten_two_adic` | `Dedekind/Main32.lean` |
| `M(10)` ≡ 10816 (mod 75600) | `natCard_monotone_ten_modEq` and two more forms | `Dedekind/Main10.lean` |
| `M(10)` ≡ 0 (mod 16), 16 (mod 27), 16 (mod 25), 1 (mod 7) | `main` in each file | `Dedekind/Data/M10mod16`, `M10mod27`, `M10mod25`, `M10mod7` |
| `M(7) = 2414682040998` | `Dedekind.M7_exact` | `Dedekind/Data/M7exact.lean` |
| Monotone maps from the 4-cube to any finite lattice, as a sum over one table | `Dedekind.Collapse.card_cube4` | `Dedekind/Collapse.lean` |
| The same for `M(n + 4)`, for every `n` | `Dedekind.Collapse.M_add_four` | `Dedekind/Collapse.lean` |
| `M(n + 4)` without the table, for every `n` | `Dedekind.Quotient.M_add_four_trace` | `Dedekind/Quotient.lean` |

## What has to be trusted

There is no `sorry` and no `axiom` declaration. "Standard" means `propext`, `Classical.choice` and `Quot.sound`.

| Theorem | Standard axioms | `native_decide` steps |
|---|---|---|
| `card_monotone_eight`, `card_antichain_eight` | 3 | 19 |
| `M(10)` modulo 1814400 | 3 | 1425 |
| `M(10)` modulo 604800 | 3 | 1418 |
| `M(10)` modulo 128 | 3 | 1251 |
| `M(10)` modulo 81 | 3 | 18 |
| `M(10)` modulo 64 | 3 | 968 |
| `M(10)` modulo 302400 | 3 | 1135 |
| `M(10)` modulo 151200 | 3 | 655 |
| `M(10)` modulo 75600 | 3 | 167 |
| `Dedekind.M7_exact` | 3 | 1 |
| General theorems (`card_cube4`, `M_add_four`, `γ_eq_Gr`, `K_iso`, `Rep.term_eq`, `M_eq_antichains`, `Cert.sound_mod`, `count_grid`, `count_cube`, `trace_quotient`, ...) | 3 | 0 |

**Why `native_decide`.** The general theorems reduce a count over 2^256 candidate functions to finite checks that still take minutes of
compiled code, so we run them as compiled code instead of replaying them in Lean's kernel.

**What this means.** Each `native_decide` step adds one axiom, which says that a compiled program returned `true`. The numerical theorems
therefore trust, besides Lean's kernel, also Lean's compiler and runtime and the C compiler shipped with Lean. The libraries
`DedekindCompute`, `DedekindFast`, `DedekindGrid`, `DedekindSplit`, `DedekindHalf`, `DedekindPar`, `DedekindTwo`, `DedekindPair`, `DedekindMore` and
`DedekindRot` are precompiled to native code (`precompileModules`, `-O3`). The programs themselves are proved correct in Lean.
A kernel-only proof of the numerical results is not given here.

The Python scripts and JSON files in `gen/` only proposed the certificates for the part modulo 75600. Nothing in them is trusted. The search programs
for the certificates modulo 32, 64, 128 and 81 are not included; Lean checks the certificates without them, and recomputes every count.

## Build

You need [elan](https://github.com/leanprover/elan); it installs Lean 4.33.0 by itself. Mathlib is pinned to v4.33.0.

```
lake exe cache get
lake build Dedekind.Main8     # M(8) only
lake lean Main.lean           # shows the statement and its axioms
lake build                    # M(8), M(7), M(10) mod 75600, general theorems
lake build Dedekind.Main32    # M(10) mod 151200
bash build.sh                 # M(10) mod 302400 and everything above (about an hour and a half)
bash build128.sh              # then M(10) mod 128 and mod 604800 (more than a day)
bash build81.sh               # then M(10) mod 81 and mod 1814400 (about two and a half hours)
```

**Memory.** One count for the proof modulo 64 needs about 11 GB, and one program for the proof modulo 81 about 13 GB. On a machine with 16 GB use the
three scripts, which run the heavy counts one at a time, and not `lake build Dedekind.Main1814400`, which could start several at once. Plain
`lake build` leaves these parts out on purpose.

Measured from scratch on 4 cores and 16 GB, with Mathlib from its cache (26 December 2026): `lake build` took 12 minutes, `Dedekind.Main32` after it another
26 minutes, and all of `build.sh` 93 minutes, of which the last 8 are the negative controls. `M(8)` alone takes about 4 minutes.
The parts modulo 128 and modulo 81 were built in steps (27 and 28 December 2026), several files at a time, and not in one run from scratch. The times of
the 159 count files modulo 128 add up to about 30 hours; the longest took 5.2 hours.

Further checks. The first four work after a plain `lake build`; the others need the scripts.

```
lake lean checks/AxiomsMain8.lean      # axioms of the M(8) theorems
lake lean checks/AxiomsM8.lean         # axioms of the general theorems behind M(8)
lake lean checks/NegativeM8.lean       # wrong value, wrong weight, missing class: refused
lake lean checks/NegativeCert.lean     # wrong residue, missing subgroup, wrong weight: refused
lake lean checks/AxiomsCount.lean      # number of native_decide axioms for each main theorem
lake lean checks/AxiomsMain1814400.lean  # all axioms modulo 1814400; output saved in checks/axioms1814400.txt
lake build Neg64                       # the same kind of controls for the proof modulo 64
lake build Neg128                      # modulo 128 (after build128.sh; 23 minutes)
lake build Neg81                       # modulo 81 (after build81.sh)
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

For the powers of 2 the group is a Sylow 2-subgroup of `S_10` times the duality, of order 512. The certificate modulo 64 lists its 16468 subgroups of order
at least 16 (`Data/M10mod64Cert.lean`). The counts for orders 32 and up come from the proof modulo 32. There are 456 new counts for
order 16. They are needed only modulo 64 (`SylowMod.lean`):

- 440 by a counter that splits into independent parts and uses symmetry (`Split.lean`);
- 14, for groups that contain two disjoint swaps, by a sum over a lattice of invariant functions of six variables (`FoldSum.lean`, `FoldLink.lean`);
- 2 from the count for a larger group and counts with prescribed values (`Half.lean`).

The certificate modulo 128 adds the subgroups of order 8 (`Data/M10mod128Cert.lean`), with 255 new counts in 159 files. Most use the same counter, some of
them in pieces to save memory (`Par.lean`). The heavy ones use formulas, each a general theorem with the three standard axioms only:

- two flipped pairs of variables with commuting twists (`TwoTwist.lean`, `TwoLink.lean`, `TwoSym.lean`);
- a twisted exchange of two pairs, also with duality (`Pair.lean`, `PairLink.lean`, `PairS.lean`);
- four variables under the regular Klein group (`Klein.lean`), and the dihedral group on two pairs (`Wreath.lean`);
- two swaps and a duality (`Quad.lean`);
- monotone maps from the 3 × 3 grid as a sum of squares over the centre (`Cube.lean`).

For the powers of 3 the group is a Sylow 3-subgroup of `S_10`, of order 81. The certificate modulo 81 has 49 subgroups. The counts for orders 9 and up
come from the proof modulo 27. The three new ones, for one, two and three disjoint 3-cycles, use one formula over all 7828354 monotone functions of six
variables (`Rot.lean`, `RotLat.lean`, `RotZeta.lean`, `RotOne.lean`, `RotTwo.lean`).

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
  [arXiv:2610.36196](https://arxiv.org/abs/2610.36196). It also uses compiled evaluation. See "Related work" above.
- **Residues of M(10).** These residues were public before our proofs. The proofs use no value from these sources:
  - mod 27: GitHub user calgulbenkian, [V3R1T4S pull request 1166](https://github.com/elder-plinius/V3R1T4S/pull/1166) (18 November 2026);
  - mod 16 and mod 27, with the weighted small-orbit method and the duality: C. D. Long,
    [order-theory/dedekind](https://github.com/long-mathematics/order-theory/tree/main/dedekind) (8 December 2026);
  - mod 25 and mod 32, combined as 86416 mod 151200: GitHub user taloscoreagent,
    [unsolved-science pull request 3628](https://github.com/Okidoki9903/unsolved-science/pull/3628) (10 December 2026);
  - mod 5 and mod 7: B. Pawelski, A. Szepietowski and B. Szepietowski, *Congruences for Dedekind numbers*,
    [arXiv:2611.13887](https://arxiv.org/abs/2611.13887).
- **Vanishing lemma** (`LemmaZ.lean`, untwisted case): P. J. Cameron, P. Frankl, W. M. Kantor, *Intersecting families of finite sets and
  fixed-point-free 2-elements*, European J. Combin. 10 (1989), 149–160, who credit Isbell.
- **The definition of `M`** agrees with the one in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
- [Mathlib](https://github.com/leanprover-community/mathlib4) and Lean 4.

The searches for earlier formal proofs and earlier residues, in December 2026, used AI-assisted searches of the web, GitHub, arXiv, OEIS and the public
channels of the Lean Zulip. They were not exhaustive; for example, the Archive of Formal Proofs was not searched directly. Corrections are welcome: please open an issue.

## License and citation

Apache License 2.0, see [LICENSE](LICENSE). To cite, see [CITATION.cff](CITATION.cff).
