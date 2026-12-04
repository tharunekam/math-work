# Zero-free matching integrals on long rectangular boards

For every integer rank $k\ge2$ and board dimensions $m,n\ge k$, on a board of independent rate-one exponential costs the moment generating function of the minimum $k$-matching cost is nonzero on the entire open disk $|z|<mn/k$ whenever

$$
\max(m,n)\ge 18000\,k\sqrt{k}.
$$

The shorter dimension may equal $k$. The equivalent integer test is $324000000\,k^3\le\max(m,n)^2$. At each fixed rank, the unrestricted conjecture therefore reduces to the finite set of sorted pairs $k\le n\le m$ with $m^2<324000000\,k^3$. For each of these dimension pairs, the reduced condition still quantifies over its entire complex disk. [Mathematical proof](uniform-three-halves-rectangle.md) · [Explicit constant](three-halves-constant.md)

The pinned two-file build compiled the authenticated 389,365-byte H1 file and the 148,957-byte continuation generated from the remaining 47 modules. It checked seven declarations, including the literal integral, the dimension-reduction equivalence and the original division-free array conclusion. All seven use only `propext`, `Classical.choice` and `Quot.sound`. The raw receipt has SHA-256 `d26e5dbae0e9465b153ef6e6d9f7d108ddf786185dd8530d815dd229e6fa2b14`. [Pinned run](https://github.com/tharunekam/math-work/actions/runs/47353345117/job/145111270364) · [Raw receipt](long-dimension-bundled-lean-receipt.json) · [Independent source and kernel review](independent-review/LONG_DIMENSION_BUNDLED_KERNEL_REVIEW.json)

An independent modular build compiled the original 144 source files and checked all 575 named declarations. The 144 sources reconcile exactly with the 97 authenticated H1 modules and the 47 modules in the generated continuation. The raw modular receipt has SHA-256 `2c2d4f06c365d7891f162e744bd1de7d3082b9e730784df69360885486ddeef1`. [Full modular run](https://github.com/tharunekam/math-work/actions/runs/47353404130/job/145111470257) · [Modular receipt](long-dimension-full-lean-receipt.json)

## Physical integral and moment estimates

The original integral equals the marked death polynomial evaluated at mark one, multiplied by the nonzero contribution of the path with no deaths. Rescaling the polynomial's binomial moments by powers of $m/k$ gives a recurrence valid through the last degree of every row. [Physical identification](lean/QueuePhysicalDeathPolynomial.lean) · [Scaled recurrence](lean/QueueScaledDeathRow.lean)

Let $r_j$ be the actual first moment in row $j$, and set $e_j=\max(|r_j-r_{j-1}|,|r_j|/j)$. The sorted-board calculation gives $\sum_{j=1}^k e_j^2\le8000/k$. Finite harmonic sums control the increments even when the shorter dimension is close to $k$. [Physical energy estimate](lean/QueuePhysicalEnergy.lean) · [Sorted-board calculation](lean/QueueDegreeOneRectangle.lean) · [Harmonic sums](lean/QueueHarmonicEnergy.lean)

After translating the moments by $r_j$, the linear term vanishes. At displacement $h\ge2$, subtracting the first variation gives the factor $1-h$ in the binomial expansion. This bounds the remainder in degree $d$ by $2d!\,b_j^d(e_j/b_j)^2$. At the last degree, the multiplier of the missing moment from the preceding row is exactly zero. These two identities support the induction on degree and then on row. [Translation estimate](lean/QueueFactorialTranslation.lean) · [Last-degree identity](lean/QueueActualCentered.lean) · [Disk estimates](lean/QueueCenteredPivot.lean) · [Induction](lean/QueuePhysicalCenteredBounds.lean)

The proof uses $b_j^2=k^{-1}+2500\sum_{i=1}^j e_i^2$. The positive initial value permits division at stages where the mean is stationary. Since $b_k\sqrt{k}\le4500$, the exact binomial reexpansion at the final mean has a nonzero constant term that dominates the sum of all higher terms. [Radius estimate](lean/QueueEnergyRadius.lean) · [Terminal polynomial estimate](lean/QueueDimensionTerminal.lean)

The final statements cover both orientations of the board, the Lebesgue integral over its nonnegative orthant with the matching minimum written explicitly, and the division-free recurrence with the catalog's two equations. Wästlund’s published matching recurrence supplies the probabilistic starting point. The queue formulation builds on the earlier W08 death-queue calculation. [Physical theorem and finite remainder](lean/QueueLongDimension.lean) · [Array theorem](lean/QueueLongDimensionArray.lean) · [Queue transform](queue-occupation-transform.md) · [H1 source and reproduction](h1-preflight/REPRODUCE_H1.md)

## Reproduction

The archived H1 source and a generated second file give a shorter reproduction of the modular check. The generator verifies all 97 H1 module hashes against their authenticated manifest, then traverses the remaining dependencies in import order. From the problem directory, run the following commands.

~~~sh
build_dir="$(mktemp -d)"
python3 build_dimension_bundle.py --sources lean \
  --output "$build_dir/QueueDimensionBundled.lean" \
  --manifest "$build_dir/DIMENSION_BUNDLE_MANIFEST.json"
cmp "$build_dir/QueueDimensionBundled.lean" lean/QueueDimensionBundled.lean
cmp "$build_dir/DIMENSION_BUNDLE_MANIFEST.json" DIMENSION_BUNDLE_MANIFEST.json
cp lean/GhostHOneStepCandidate.lean "$build_dir/"
~~~

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. In the pinned formal-conjectures checkout, with its dependencies built and the same output directory available, compile both files and inspect the physical and recurrence conclusions.

~~~sh
lake env sh -c '
  set -eu
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$1" -o "$1/GhostHOneStepCandidate.olean" "$1/GhostHOneStepCandidate.lean"
  lean --root="$1" -o "$1/QueueDimensionBundled.olean" "$1/QueueDimensionBundled.lean"
  lean --root="$1" --stdin
' sh "$build_dir" <<'LEAN'
import QueueDimensionBundled
#print axioms WastlundQueueLongDimension.literal_integral
#print axioms WastlundQueueLongDimension.finite_remainder
#print axioms WastlundQueueLongDimensionArray.nonzero
LEAN
~~~
