# Near-cubic windows inside a single infinite integer B₃ enumeration

Fix any 0<θ<1. For every fixed leading coefficient α>0 satisfying αθ²≥10⁶, there is one strictly increasing sequence f(1),f(2),... of positive integers with B₃ range and an unbounded sequence N_j for which

    sup_{ceil(θ N_j)≤n≤N_j} |f(n)−α n³| ≤ C(α) N_j².

One can prescribe any finite positive B₃ prefix exactly and require N_j to exceed arbitrary given lower bounds at each stage. Also f(n)/n³ can be required to have unbounded limsup between the selected windows. Thus the example is compatible with the existing Helm theorem and does not give a counterexample to the root. It shows that a globally irregular B₃ enumeration can return infinitely often to a concrete smooth cubic profile, uniformly on an entire window of prescribed multiplicative width, at error o(N_j³). The same estimate holds for any one fixed real cubic with leading coefficient α since the lower-degree terms are O(N_j²).

## A finite extension with a prescribed range of ranks

Set λ=(18/α)^(1/3) and assume λ<θ²/16. Given an existing finite prefix P of m₀ elements and maximum M (take M=0 for the empty prefix), choose a prime p>max(2M,5), as large as necessary in the argument. Set R=6p and

    v_x = x R² + [x²]_p R + [x³]_p         for 1≤x<p, x≡1 (mod 4).

The brackets stand for least nonnegative residues. Any subset Q of these integers can be appended to P without creating a nontrivial triple-sum equality. In fact each old value occupies only the lowest digit. In a triple sum no digit carries, because the digits of every summand are less than p. The top digit modulo four gives the number of new summands, an integer from zero to three. If that number is three, equality of field power sums of orders one, two, three identifies the unordered triple by Newton's identities in characteristic p>3. If there are two new summands, equality of the two upper digits gives the first two field power sums of the two new parameters, identifying their unordered pair. The old summand is then the same. If there is one new summand, the top digit identifies its parameter, and the pair of old summands is unique by the B₂ property of P. The all-old case follows by hypothesis. The map x↦v_x is increasing, and its smallest admissible value is greater than M.

Let N=floor(λp), n₀=ceil(θN) and y_n=α n³/R². Uniformly over n₀≤n≤N we have y_n≤p/2 and

    y_(n+1)−y_n ≥ (3α/36)(θN/p)² → 3θ²/(2λ) > 24

as a lower bound in the sense that the right side before the arrow tends to the displayed constant. Put x_n equal to the largest integer ≤y_n congruent to 1 modulo four. For large p these are distinct increasing admissible parameters. There are enough earlier admissible x to fill all ranks m₀+1,...,n₀−1: one has y_(n₀)/p→θ³/2, so the number of admissible parameters strictly below x_(n₀), divided by p, tends to θ³/8. The number of required intervening ranks divided by p tends to θλ<θ³/16. Choose any required number of these smaller parameters in order, then use v_(x_n) at every prescribed rank. This constructs exactly N terms.

Since |x_n−y_n|<4 and the remaining two digits contribute less than (p−1)(R+1), we obtain

    |v_(x_n)−α n³| ≤ 4R²+(p−1)(R+1) < 5R².

For fixed λ and p sufficiently large, p≤2N/λ, proving the required uniform O_α(N²) bound. Iterating generates the infinite set. Taking p²/(m₀+1)³→∞ across stages also forces the normalized values at the first newly appended rank to be unbounded. Every finite prefix retains B₃, so the infinite union has B₃ range.

## Dependencies and scope

The construction uses only the elementary moment-curve certificate, the ordered positional encoding, and the two product estimates above. Helm's global regular obstruction is already formalized in [upstream pull request 20770](https://github.com/lefttosolve2/open-math-agents/pull/20770). For complementary fine-scale lower bounds on error on a single multiplicative window see [EllipticCubicMultiplicity.md](EllipticCubicMultiplicity.md).

## Completing the construction with αθ² bounded below by an absolute constant

The preceding one-period proof assumed θ²>(16)(18/α)^(1/3). Allowing the top digit to pass through several residue periods improves this to αθ²≥10⁶. The quadratic error rate, prescribed prefix, and single infinite B₃ conclusion all persist.

Pick a large prime p>2M and N=floor(p/16), set R=6p, and define a real function y on [0,N] by

    y(s) = (α/(4R²)) (θN)² s                for s≤θN,
    y(s) = (α/(4R²)) s³                    for s≥θN.

This is increasing and convex. For sufficiently large p its smallest slope is greater than 8, since that slope tends to αθ²/(144·16²). Let g be the derivative of its inverse on [0,y(N)] extended by zero to [y(N),∞). Values at the finitely many discontinuities may be chosen by one-sided limits. It is nonnegative, nonincreasing, bounded by 1/8 and has integral N. The number of residue periods met by [0,y(N)] is bounded by some K=K(α) independent of p, because y(N)/p≤α/(144·16³).

For every interval I⊂[0,p) of length h the number of integers n∈[1,N] with y(n) modulo p in I is at most

    h (1/8+N/p) + K + 1.

Indeed every translate I+jp contributes at most one plus the integral of g on its intersection with the range. For each u∈[0,p), monotonicity gives sum_{j≥0}g(u+jp) ≤ g(0)+p^(−1) integral g: terms with j≥1 are bounded by integrals over the preceding length-p intervals divided by p. Consequently the integral contributions satisfy the claimed bound.

Partition [0,p) into intervals with integer endpoints of lengths between H and 2H, where H≥4(K+2) is a fixed integer. This is possible for large p by adjoining a final short remainder to the preceding interval. Each interval contains fewer requests than integer residues. In each interval assign distinct available integer residues to all its requests in order of their original rank. If y(n)=j_np+u_n, let z_n=j_np plus the assigned residue. Then |z_n−y(n)|≤2H, the residues z_n modulo p are distinct, and the z_n are strictly increasing: ordering is respected separately within each period and bin, and distinct bins or periods are already ordered.

For n>m₀ append

    w_n=(4z_n+1)R² + [z_n²]_p R + [z_n³]_p.

The top coefficient can exceed R because it is the most significant digit. The two lower digits still do not carry in a three-sum. The top coefficient modulo four determines its number of outer summands, and after subtracting that number and dividing by four equality implies equality of the first field moments of the parameters z_n. The middle and bottom digits supply the other two field moments in the all-outer case, or the first two field moments in the two-outer case. The injective parameter residues identify the actual distinct outer values. In the one-outer case top-coefficient equality already identifies the sole z_n. This proves B₃ for the union with the entire fixed prefix. Every w_n exceeds M and w_n increases with n. For θN≤n≤N,

    |w_n−αn³| ≤ (8H+1)R²+(p−1)(R+1) = O_α(N²).

The original iteration now proves the conclusion under the improved coefficient condition.

## Related extension theorem

Guoqing Wang and Wenkai Yang construct positive-upper-density, zero-lower-density B_h extensions through every prescribed finite B_h set using positional encodings of the finite-field moment curve. The rank-by-rank cubic approximation and the folding of requests across residue periods are additional requirements in the construction above. [Wang and Yang, November 2026, abstract and Theorem 1.1](https://arxiv.org/abs/2611.01871).
