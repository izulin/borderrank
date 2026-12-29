# Arithmetic Tensor Geometry at Finite Size: Stronger Lower Bounds for Matrix Multiplication

**[Pathway](https://pathway.com/)** · 26 December 2026

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Proof map](#proof-map) · [Lean formalization](formalization/README.md) · [Audit](formalization/audit.txt)

**The matrix multiplication exponent misses a growing factor in the
cost of one product.** Let $S_N$ be the tensor for multiplying two
$N\times N$ matrices. Its asymptotic rank is $N^\omega$. Over every field,
[Theorem 1.1](main.pdf#page=2) gives absolute constants
$c>1/11\,550$ and $C$ such that for all sufficiently large $N$,
the geometric border rank satisfies

$$
N^\omega(\log N)^c \le B(S_N) \le C N^\omega\sqrt{\log N}.
$$

The lower bound rules out $O(N^\omega)$ multiplication gates in a
[division-free circuit](formalization/BorderRank/SeparationRate.lean#L159)
that computes every output entry as a formal polynomial. The upper
bound counts terms in a degeneration. Extracting the exact product
can take additional work.

Call the ratio $B(S_N)/N^\omega$ the overhead. At sizes $N=2^j$,
the upper bound is sharp up to constants on a set
of indices $j$ of positive lower logarithmic density. On a set of
natural density one, the overhead is $(\log N)^{1/2+o(1)}$.
Whether the exponent $1/2$ holds up to $o(1)$ at **every** large
size remains open.

## Proof map

The [diagram on page 9](main.pdf#page=9) gives three routes to
Theorem 1.1. A batch of $r$ independent products is a direct sum of
$r$ copies of the same tensor. All three tensor factors share the
index that selects the copy.

| Question | Main steps | Conclusion |
| --- | --- | --- |
| What must one product cost at every size? | [Compress the shared index](main.pdf#page=4), then [repeat a conversion](main.pdf#page=5) between two direct sums. | The [batch lower bound](formalization/BorderRank/Manuscript.lean#L51) gives the separation at $r=1$. |
| How often is the upper bound sharp? | [Share scalar multiplications](formalization/BorderRank/TripodPacking.lean#L50) across sizes and [bound the sum of squared reciprocal costs](formalization/BorderRank/AvailableTensor.lean#L92). | Applying the estimate to the identity conversion gives [many sizes](formalization/BorderRank/Manuscript.lean#L27) that work for every $r$ simultaneously. |
| How do we attain the upper bound? | [Separate polynomial blocks](formalization/BorderRank/SteeringRelease.lean#L92), then [correct the changing ratios of the three dimensions](main.pdf#page=27) as the polynomial splits. | The [rectangular construction](formalization/BorderRank/AvailableUnsorted.lean#L90) costs a factor $O(\sqrt{\log N})$ for squares. |

The upper bound also helps prove lower bounds. When a split leaves
some dimensions short of a target, the construction supplies the
missing factors. A cheaper completion leaves more independent copies,
which tightens the [count of exceptional shapes](main.pdf#page=31)
and the [estimate for growing widths](main.pdf#page=38).

For example, take an $N\times K$ by $K\times N$ product with
$K=N^\beta=\sqrt N\,2^{(\log_2 N)^{3/4}}$. The construction gives
overhead $O((\log N)^{1/4})$ above $N^{\omega(1,1,\beta)}$.
Even if the batch size varies with $N$ up to $2^{\sqrt{\log_2 N}}$,
an overhead of $o((\log N)^{1/4})$ per product is possible only on a
density-zero set of indices $j=\log_2 N$.

## Results and Lean statements

Each theorem number links to the PDF and each Lean name to its
declaration. The [full Lean proof map](formalization/PROOF-MAP.md)
lists all parts, quantifiers and supporting lemmas. For a rectangular
product $T$, write $P$ for its asymptotic rank and $D$ for the number
of entries in the largest matrix.

| Result | Guarantee | Lean statements |
| --- | --- | --- |
| [1.1](main.pdf#page=2) | Separation from $N^\omega$ at every large size and sharp bounds at many dyadic sizes | [separation](formalization/BorderRank/SeparationRate.lean#L44), [squares](formalization/BorderRank/Manuscript.lean#L27) |
| [1.2](main.pdf#page=3) | If the overhead at $2^m$ is at most $m^{1/2-\delta}$, the weighted geometric mean of the best batch overheads through $m$ is $\Omega_\delta(m^{\delta^2})$ | [batches](formalization/BorderRank/Manuscript.lean#L59) |
| [2.1](main.pdf#page=4) | Optimal compression of a shared copy index, with a matching construction using a square product | [compression](formalization/BorderRank/Manuscript.lean#L82) |
| [3.1](main.pdf#page=5) | Lower bounds on the cost of converting one direct sum into another | [conversion](formalization/BorderRank/Manuscript.lean#L94) |
| [3.2](main.pdf#page=5) | One conversion bounds the sum of squared reciprocals of the best weighted batch overheads over any interval of dyadic sizes | [trade](formalization/BorderRank/AvailableTensor.lean#L92) |
| [4.1](main.pdf#page=6) | A lower bound for every rectangular shape, size and batch, in terms of $P$, $D$ and $r$ | [all_batches](formalization/BorderRank/Manuscript.lean#L112) |
| [4.2](main.pdf#page=6) | $B(T)=O(P(1+\sqrt{\log(P/D)}))$ when the two largest sides have comparable logarithms | [all_rectangles](formalization/BorderRank/AvailableUnsorted.lean#L90) |
| [4.3(i)](main.pdf#page=7) | Both density conclusions for every fixed shape whose reciprocal exponents form a strict triangle | [moment](formalization/BorderRank/Manuscript.lean#L121), [fixed](formalization/BorderRank/Manuscript.lean#L135) |
| [4.3(ii–iii)](main.pdf#page=7) | Lower bounds at every large size for almost every strict shape and separately for almost every $\beta>1/2$ on the line $(1,1,\beta)$ | [typical](formalization/BorderRank/Manuscript.lean#L152), [line](formalization/BorderRank/Manuscript.lean#L162) |
| [4.4](main.pdf#page=7) | A common overhead bound for a positive-measure set of exponents $\beta>1/2$ must be $\Omega(\sqrt{\log N})$ | [widths](formalization/BorderRank/Manuscript.lean#L171) |
| [4.5](main.pdf#page=7) | For $K=\sqrt N\,2^{(\log_2 N)^\alpha}$, quadratic cost for $0<\alpha\le1/2$ and a density bound for varying batches when $1/2<\alpha<1$ | [quadratic](formalization/BorderRank/AvailableRemaining.lean#L110), [curves](formalization/BorderRank/Manuscript.lean#L196), [quarter](formalization/BorderRank/Manuscript.lean#L218) |
| [J.1](main.pdf#page=36) | A constant gap above $N^2$ at $K=\lceil\sqrt N\rceil$ and a quantitative bound below the threshold | [threshold_lower](formalization/BorderRank/Manuscript.lean#L228), [threshold](formalization/BorderRank/Manuscript.lean#L240), [threshold_tail](formalization/BorderRank/AvailableRemaining.lean#L121) |

## Build

To typeset the paper, run `tectonic main.tex` or `latexmk -pdf main.tex`
in this directory. The source includes the bibliography and figures.

The [Lean verification guide](formalization/README.md#reproduce-the-checks)
gives the toolchain and the pinned companion checkout for
[thin matrix multiplication](https://github.com/izulin/thinmatmul).
After setup, run the following command from this directory to build the
proofs, audit their axioms and replay them in a fresh kernel.

```sh
./formalization/verify.sh --kernel
```

The [appendix guide](formalization/PROOF-MAP.md#how-the-proof-follows-the-appendices)
explains the direct spectral proof used in Appendix H and the specialization
of Lemma K.1 used for Theorem 4.5.

[Pathway research](https://pathway.com/research/)
