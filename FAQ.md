# Questions and answers

*AI disclosure.* The author proposed ideas, chose the directions and guided the work. An AI system (Claude, Anthropic) wrote the Lean
code, worked out the detailed arguments and proofs, did the computations and drafted this text. The code and the proofs have not been
checked in full by a human expert. The author takes full responsibility for the content.

## Which method is this? Is it Wiedemann's, or the one used for M(9)?

It is not a formalization of Wiedemann's 1991 computation. Only his value is confirmed.

The starting point is Jäkel's formula for `M(n + 4)` ([arXiv:2304.00895](https://arxiv.org/abs/2304.00895), Theorems 7 and 8), which he used with `n = 5`
to compute `M(9)` in 2023. Here `n = 4`. For an interval `[x, y]` of the lattice of monotone functions of `n` variables, write `⊥(z)` for the size of
`[x, z]` and `⊤(z)` for the size of `[z, y]`. Jäkel multiplies two matrices for every pair `(a, b)`. We use the identity

    (α_ab β_ab)(c, e) = Σ_d κ_d([a∧c, b∨c]) · κ_d([b∧e, a∨e]),    κ_d([p, q]) = ⊥(d∧p) · ⊤(d∨q).

The right side depends only on two intervals, so all the products are entries of one table per interval `[x, y]`. No matrix product per pair is
needed. The identity is a short regrouping (theorem `γ_eq_Gr`) and holds in every finite lattice. We did not find it in the literature; the closest
earlier idea we know is Algorithm 3 of Fidytek, Mostowski, Somla and Szepietowski (2001).

## How does it differ from P-coefficients?

The other 2023 computation of `M(9)`, by Van Hirtum et al. ([arXiv:2304.03039](https://arxiv.org/abs/2304.03039)), splits off two variables, not four. It
sums over pairs `α, β` in the larger lattice for `n + 2`, and the weight of a pair is a P-coefficient, which is found by counting connected
components of a graph. Splitting off four variables means a much smaller lattice with a more expensive term for each interval. For a proof
in Lean this is convenient: for `M(8)` the lattice has only 168 elements and there are 325 interval classes.

## Does it scale to M(9) or M(10)?

The general theorems (`M_add_four`, `K_iso`, `Rep.term_eq`) hold for every `n`. Only the tables and the list of classes are specific to `n = 4`.

- **M(9)** needs the lattice of monotone functions of 5 variables, with 7581 elements. The obstacle is memory. By our estimate the table of the
  largest interval alone takes about 4 TB, so it would have to be cut into tiles. This has not been done.
- **M(10)** needs the lattice with 7828354 elements. That is far beyond this method as it stands. The exact value of `M(10)` is unknown, and only
  its residue mod 75600 is proved here.

## Where does the build time go?

`M(8)` is not the slow part. Built from scratch on 4 cores, with Mathlib from its cache, it takes about 4 minutes; the 8 numerical jobs take about
6 minutes of CPU time together. The whole repository takes about 22 to 25 minutes, and one fixed-point count for `M(10)` takes 16 to 20 of them.

## Which data representation is used?

- **M(8).** The 168 lattice elements are indices of type `Nat`, with order, meet and join in flat arrays. Table entries fit in 64 bits (they are at most
  168^5, about 1.3 · 10^11), but a product of two of them may not, so the final sums can use big integers.
- **M(10).** A set of points of the 10-cube is one `Nat` of 1024 bits. Counting branches on one point and stores the results in a hash map. The
  largest count stores 6.4 million states, reduced by symmetries that are checked in Lean.

## Could it be faster?

Probably. We have not tried the following, so these are guesses:

- `UInt64` arrays for the table entries, with 128-bit accumulation, instead of boxed `Nat` arrays. Overflow bounds would have to be proved.
- Building the table by zeta transforms on the lattice instead of directly.
- Using the symmetries of each interval inside its term.
- For the residues, fixed-width words for the 1024-bit sets. There the hash map may matter more than the arithmetic.

## Could `native_decide` be avoided?

Not tried. The general theorems do not use it. For the 19 numerical steps of `M(8)`, a kernel-only proof would need a different evaluation strategy.
