# Arithmetic Tensor Geometry at Finite Size: Stronger Lower Bounds for Matrix Multiplication

**[Pathway](https://pathway.com/)** · 26 December 2026

[Paper (PDF)](main.pdf) · [LaTeX source](main.tex) · [Proof map](main.pdf#page=9) · [Lean formalization](formalization/README.md)

Let $S_N$ be the tensor for multiplying two $N\times N$ matrices.
Its asymptotic rank is $N^\omega$, where $\omega$ is the matrix
multiplication exponent. **For one product, the geometric border rank
$B(S_N)$ exceeds $N^\omega$ by a polylogarithmic factor.**

Over every field, [Theorem 1.1](main.pdf#page=2) gives
absolute constants $c,C>0$ such that for all sufficiently large $N$,

$$
N^\omega(\log N)^c \le B(S_N) \le C N^\omega\sqrt{\log N}.
$$

For **infinitely many powers of two** $N$, we prove the matching lower
bound $B(S_N)=\Omega(N^\omega\sqrt{\log N})$. For $N=2^j$, the extra
factor is $(\log N)^{1/2+o(1)}$ on a set of indices $j$ of natural
density one. Whether the exponent $1/2+o(1)$ holds at every sufficiently
large size remains open.

What does this mean for algorithms? Suppose a division-free arithmetic
circuit computes every entry of the product as a formal polynomial.
Its $s$ multiplication gates give a [rank decomposition with at most $2s$ terms](formalization/BorderRank/Circuit.lean#L148).
Since border rank is at most rank, the [circuit lower bound](formalization/BorderRank/SeparationRate.lean#L159)
rules out $O(N^\omega)$ multiplication gates. The upper bound counts
terms in a limiting formula. Recovering the exact product can take more work.

## Proof map

Why study batches to bound the cost of one product? Strassen's formula
reduces one large product to seven smaller ones. A saving on a batch
of seven can therefore make the large product cheaper.
[Theorem 1.2](main.pdf#page=3) gives a converse. A sufficiently large
saving on one square forces up the average cost per product in batches
of smaller squares.

The paper extends arithmetic tensor geometry to conversions between
finite direct sums. In a batch of $r$ independent products, all three
tensor factors share the index selecting one of the $r$ copies. The
[proof diagram](main.pdf#page=9) traces how this shared index enters
the three parts of Theorem 1.1.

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

## What changes for rectangular products?

For an $N\times K$ by $K\times N$ product with $K=\sqrt N$, only a
constant factor separates border rank from asymptotic rank.
[Theorem J.1](main.pdf#page=36)
and the [thin matrix multiplication bound](https://github.com/izulin/thinmatmul)
place the border rank between $(1+\delta)N^2$ and $(2+o(1))N^2$
for an absolute $\delta>0$.

Now increase the middle dimension to
$K=N^\beta=\sqrt N\,2^{(\log_2 N)^{3/4}}$. The construction gives
an upper bound of $O(N^{\omega(1,1,\beta)}(\log N)^{1/4})$.
Even if the batch size varies with $N$ up to $2^{\sqrt{\log_2 N}}$,
a smaller order per product is possible only on a
[density-zero set](main.pdf#page=38) of indices $j=\log_2 N$.

## Results and Lean statements

Each theorem number links to the PDF and each Lean name to its
declaration. The [full Lean proof map](formalization/PROOF-MAP.md)
lists all parts, quantifiers and supporting lemmas. For a rectangular
product $T$, write $P$ for its asymptotic rank and $D$ for the number
of entries in the largest matrix. The overhead is $B(T)/P$ for one
product and $B(T^{\oplus r})/(rP)$ for a batch of $r$ products.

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

## Related research

[Thin Matrix Multiplication in O(N²) Time](https://github.com/izulin/thinmatmul)
gives an upper bound of $N^\omega 2^{O((\log\log N)^2)}$ on square
border rank. The [construction here](main.pdf#page=6) reduces the extra
factor to $O(\sqrt{\log N})$. The lower bounds extend
[arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
to finite tensor conversions. The [Lean proof map](formalization/PROOF-MAP.md)
explains how the proofs use both earlier works.

[More research at pathway.com](https://pathway.com/research/)

<a id="build"></a>

## Reproducing the results

To typeset the paper, run `tectonic main.tex` or `latexmk -pdf main.tex`
in this directory. The source includes the bibliography and figures.

The [Lean 4 formalization](formalization/README.md) covers all eleven
theorems and the circuit lower bound. The [proof map](formalization/PROOF-MAP.md)
links each result to its Lean declaration.

Install elan, Bash 4 or later and Python 3.10 or later. Follow the
[setup instructions](formalization/README.md#reproduce-the-checks)
to check out the pinned thin matrix multiplication proofs alongside
this repository. From the repository root, run

```sh
./formalization/verify.sh --kernel
```

This builds the proofs from source, [audits their axioms](formalization/audit.txt)
and replays them in a fresh Lean kernel.

## Citation

```bibtex
@misc{pathway2026borderrank,
  author = {{Pathway}},
  title  = {Arithmetic Tensor Geometry at Finite Size: Stronger Lower Bounds for Matrix Multiplication},
  year   = {2026},
  note   = {Preprint, 26 December 2026},
  url    = {https://github.com/izulin/borderrank}
}
```
