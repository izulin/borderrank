# Lean proof map for Arithmetic Tensor Geometry at Finite Size

[Paper](../main.pdf) · [Diagram on page 9](../main.pdf#page=9) · [Replay instructions](README.md)

The table uses the namespace `BorderRank.Manuscript`. Where a paper
statement combines several conclusions, the entries identify all of them.
The remaining names in this guide are relative to `BorderRank`.

| Result | Lean declarations | What to check |
| --- | --- | --- |
| [1.1](../main.pdf#page=2) | [separation](BorderRank/SeparationRate.lean#L44), [square_limit](BorderRank/SeparationRate.lean#L29), [multiplications](BorderRank/SeparationRate.lean#L159), [squares](BorderRank/Manuscript.lean#L27), [batch_bound](BorderRank/Manuscript.lean#L51) | The ordinary-rank limit, both finite bounds, the exceptional count and both nested 9/10 proportions. A good index works for every batch size at once. |
| [1.2](../main.pdf#page=3) | [batches](BorderRank/Manuscript.lean#L59) | The liminf bound, the cost of one saving, and the implication for all large sizes. |
| [2.1](../main.pdf#page=4) | [compression](BorderRank/Manuscript.lean#L82) | The lower bound and the matching construction. The auxiliary matrix product can be square. |
| [3.1](../main.pdf#page=5) | [conversion](BorderRank/Manuscript.lean#L94) | Both the general inequality and its strict form for a center-tight output. |
| [3.2](../main.pdf#page=5) | [trade](BorderRank/AvailableTensor.lean#L92) | The minimum over all positive batch sizes is attained. The reciprocal sum holds on every interval of positive indices. |
| [4.1](../main.pdf#page=6) | [all_batches](BorderRank/Manuscript.lean#L112), [fixed](BorderRank/Manuscript.lean#L135) | Arbitrary positive sides in any order, and the strict fixed-shape consequence. |
| [4.2](../main.pdf#page=6) | [all_rectangles](BorderRank/AvailableUnsorted.lean#L90), [asymptotic_rank](BorderRank/SeparationRate.lean#L20) | The constant depends only on the ratio bound for the two largest logarithms. The normalizing price is the ordinary-rank limit. |
| [4.3(i)](../main.pdf#page=7) | [moment](BorderRank/Manuscript.lean#L121), [fixed](BorderRank/Manuscript.lean#L135) | Two-sided moment estimate, attainment of each maximum, logarithmic density and natural density. Uniformity holds on boxes intersected with the strict region. |
| [4.3(ii, iii)](../main.pdf#page=7) | [typical](BorderRank/Manuscript.lean#L152), [line](BorderRank/Manuscript.lean#L162) | Separate almost-everywhere statements for triples and for the line. In each case the exceptional set is chosen before the field. |
| [4.4](../main.pdf#page=7) | [widths](BorderRank/Manuscript.lean#L171), [widths_abs](V2.lean#L628) | The constants and starting size can vary with the width. The conclusion bounds the common overhead from below. The second version takes the absolute value of a signed comparison function. |
| [4.5](../main.pdf#page=7) | [quadratic](BorderRank/AvailableRemaining.lean#L110), [curves](BorderRank/Manuscript.lean#L196), [counts](BorderRank/Manuscript.lean#L209), [quarter](BorderRank/Manuscript.lean#L218) | Both sides of the transition, the density-zero conclusion with varying batches, and the quantitative example at α = 3/4. |
| [J.1](../main.pdf#page=36) | [threshold_lower](BorderRank/Manuscript.lean#L228), [threshold](BorderRank/Manuscript.lean#L240), [threshold_tail](BorderRank/AvailableRemaining.lean#L121) | The rectangular gap, the estimate below the transition and the two-sided bound at the square-root width. |

For each positive `N`, [asymptotic_le_border](V2.lean#L603) and [border_limit](V2.lean#L614)
give the comparison in the introduction. The lower bound for a batch
of size one gives `N^ω ≤ B(S_N)`. Applying it to every power and using
`B ≤ R` sandwiches the roots of the border ranks between `N^ω` and a
sequence converging to `N^ω`.

The transition discussion also has direct statements. See
[transition_formula](BorderRank/AvailableTransition.lean#L13), [transition_bound](BorderRank/AvailableTransition.lean#L28),
[small_window](BorderRank/AvailableWindow.lean#L205),
[gap_window](BorderRank/Manuscript.lean#L179), and [large_window](BorderRank/Manuscript.lean#L186).
The last statement allows any prescribed factor when the scaled excess
tends to infinity and the batch is subpolynomial.

## Conventions and external inputs

* [Asymptotic.lean](BorderRank/Asymptotic.lean) identifies the exact rank
  of an `a × b` by `b × c` product with the ordinary weighted rank in the
  OpenAI library. That library orders the sides as `a,c,b`.
  [AsymptoticPrice.lean](BorderRank/AsymptoticPrice.lean) proves agreement
  with the symmetric formula, including the flat branch.
* [Circuit.Multiplies](BorderRank/SeparationRate.lean) requires a single
  division-free program to produce all entries of the product as formal
  multivariate polynomials. `Program.marked` evaluates each input on a
  basis vector times an indeterminate. The resulting two-variable
  polynomials meet [Circuit.Computes](BorderRank/Circuit.lean).
  The rank bound extracts two bilinear terms per multiplication.
  [Scalar extension](BorderRank/ScalarExtension.lean) compares geometric
  border rank with ordinary rank over the original field. The factor two
  compares rank with the multiplication count.
* [PreSpectrum.closed](BorderRank/PreSpectrum.lean) proves closedness of
  price sublevels. [Contact.semidirect](BorderRank/TripodLi.lean) proves
  the semidirect sum inequality. [Tensor.concise](BorderRank/Concise.lean)
  reduces all three leg dimensions to the flattening ranks while preserving
  mutual degeneration and every spectral price.
* [OAIExistence](BorderRank/OAIExistence.lean) extracts a single homogeneous
  system of prices on the tripod from the finite-field argument in the
  [OpenAI sources](vendor/openai-math/README.md).
  [Specialization](BorderRank/OAISpecialize.lean) and
  [OAI.all_fields](BorderRank/OAIRational.lean) extend the construction
  by specializing finite sets of coefficients and taking an ultralimit.
  [Bridge.of_atlas](BorderRank/BridgeAtlas.lean) evaluates it on coordinate
  tensors. [Net.fromPrices](BorderRank/NetAtlas.lean) proves the placement,
  composition, convexity, delivery and contraction rules.
* The geometric construction is indexed by fields in Lean's `Type`.
  [Characteristic](BorderRank/Characteristic.lean) and
  [Available](BorderRank/Available.lean) transfer the integral matrix
  tensors and their batches across infinite fields of a given characteristic.
  This gives the matrix bounds for base fields in any universe. Theorems
  2.1 and 3.1 use the same chosen contact point over an infinite coefficient
  field. One can take the algebraic closure, as in the paper.
* [Tripod.rectangular_exponent](BorderRank/TripodExponent.lean) constructs
  the auxiliary exact formulas using the finite upper bound and tensor
  powers. This explains the dependency of the lower bound on the construction.

## How the proof follows the appendices

**A and B.**
[Tripod.escape](BorderRank/TripodAssembly.lean) uses the price of
permuted labels, evaluated in [NetMatch](BorderRank/NetMatch.lean).
The reverse construction is
[Tripod.labels_square](BorderRank/TripodLabels.lean).
[AvailableRotate](BorderRank/AvailableRotate.lean) handles arbitrary arm
order. Both inequalities in Theorem 3.1 then follow from
[AvailableTensor](BorderRank/AvailableTensor.lean).

**C and D.**
[Tripod.Sharing.share](BorderRank/TripodPacking.lean) is Lemma C.1.
The square argument combines a [finite heat estimate](BorderRank/HeatStep.lean)
with a [stopping strategy](BorderRank/TripodStrategy.lean).
[Tripod.Capped.capped](BorderRank/TripodCapped.lean) proves the estimate
for bounded batches and [Trade](BorderRank/Trade.lean) removes the cap.
For rectangular products, [HeatFlow.advance](BorderRank/FlowAdvance.lean)
gives a discrete comparison for the anisotropic evolution. This leads
to the [fixed-shape moment](BorderRank/TripodRectMoment.lean).
[Batch](BorderRank/Batch.lean) derives the grouping inequality for
actual ranks, [DensityBatch](BorderRank/DensityBatch.lean) supplies actual
minimizers, and [DensityMean](BorderRank/DensityMean.lean) takes the
weighted geometric mean in logarithmic coordinates.

**E and F.**
The steps of the construction are [release](BorderRank/SteeringRelease.lean),
[change of reader interval](BorderRank/SteeringIntervals.lean),
[harvest](BorderRank/SteeringHarvest.lean),
[lengthen](BorderRank/SteeringLengthen.lean) and
[shrink](BorderRank/SteeringDyadic.lean).
The finite expectation argument for Lemma F.1 is
[success_exists](BorderRank/SteeringMartingaleShapeSuccess.lean).
It tracks the price error, the shape error and wire losses jointly.
The [schedule](BorderRank/SteeringMartingaleSchedule.lean) controls
the phase boundaries and a prescribed exit.
[SteeringShapeComplete](BorderRank/SteeringShapeComplete.lean) realizes
the construction. [AllShapes](BorderRank/AllShapes.lean) uses the thin
paper for the final products.

**G, H and I.**
[Widths](BorderRank/Widths.lean) compares different widths at one size.
The counting argument uses dyadic blocks subdivided into
`(k+1)^4` intervals at scale `2^k`. The proofs for
[the plane](BorderRank/ExceptionalPlane.lean) and
[the line](BorderRank/ExceptionalLine.lean) give the counts needed
for Theorem 4.3. In place of the general independent-output construction
in Lemma H.3, [Trial.pay](BorderRank/ExceptionalTrial.lean)
converts integer splitting trees directly to spectral inequalities.
[ExceptionalSharing](BorderRank/ExceptionalSharing.lean) combines the
answers. [DensityFixed](BorderRank/DensityFixed.lean) passes from the
finite counts to the measure statements.

**J and K.**
[Net.control](BorderRank/NetControl.lean) proves the moving-site
inequality. [TripodGap](BorderRank/TripodGap.lean) and
[ThresholdTail](BorderRank/ThresholdTail.lean) give the two estimates in J.1.
For Theorem 4.5, [Tracking.average](BorderRank/TrackingCurves.lean)
proves the reciprocal estimate of K.1 for `a = b = 1` and
`s(j) = j^(α−1/2)`, for every `1/2 < α < 1`. It allows every integer
batch cap and every choice of batch below it at each index. Choosing
a maximizer at each index gives the sum of maxima. The proof uses a
[finite stopping recurrence](BorderRank/TrackingScan.lean),
[integer simulation](BorderRank/TrackingSimulate.lean) and
[a sum over translated windows](BorderRank/TrackingSum.lean).
The broader intermediate K.1 statement for unequal long sides and a
general differentiable function is outside this specialization.
