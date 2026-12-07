# Local density and effective dyadic coverings

Let μ be the limiting measure of φ(n)/n. For x∈(0,1) write D₋(x) and D₊(x) for the lower and upper limits of μ([x−h,x+h])/h as h↓0. The set

    E* = {x : 0 < D₋(x) ≤ D₊(x) < ∞}

has the same covering bound as the [positive-derivative set](critical-hausdorff-gauge.md). Moreover, for each x∈E*, if b_k(x) is the word of its first k binary digits and C(w | k) is plain conditional Kolmogorov complexity for any fixed optimal machine, then

    C(b_k(x) | k) ≤ k − log₂ k + O_x(1)    for all sufficiently large k.

In particular if the sequence C(b_k(x) | k)−k+log₂ k is unbounded above, then the upper symmetric density at x is infinite or the lower symmetric density is zero. In the second case both one-sided masses divided by h tend to zero along a common sequence, since they are nonnegative and bounded by the symmetric quotient. This statement applies at individual points without assuming differentiability.

## What the two densities imply

If the upper density is finite, there exist K,r₀>0 such that μ([x−r,x+r])≤Kr for every 0<r<r₀. Fix a squarefree d≥2 and set r_d=φ(d)/d, Y=d². Prescribing precisely the primes of d in the Euler product through Y has probability M(Y)/φ(d), where M(Y)=∏_(p≤Y)(1−1/p). Since M(Y)≫1/log(2Y), the event has mass ≫1/[d log(2d)]. The conditional mean loss of the remaining product is at most the sum of 1/p² for p>Y, at most 1/Y. At least half the cylinder lies within 2/Y of r_d. Thus, whenever |r_d−x|+2/d²<r₀,

    K(|r_d−x|+2/d²) ≫ 1/[d log(2d)].

For large d the 2/d² term can be absorbed. If the radius is ≥r₀ the separation is immediate for large d. For an attained x=r_d keep d fixed and send Y→∞, Y≥d: the mass within 2/Y is ≫_d 1/log Y, so the upper density there is infinite. We may therefore handle the finitely many smaller d, including 1, by changing the constant. This proves |r_d−x|≥1/[n d log(2d)] throughout a class indexed by some integer n.

If the lower density is positive, a ball of radius 1/Z has full mass ≥c_x/Z for every sufficiently large integer Z. Cut off the Euler product at primes p<Y, with Y=Z³. The unconditional mean loss is at most ∑_(m≥Y)1/m²≤1/(Y−1). By Markov's inequality the probability that the loss exceeds 1/Z is O(Z^(−2)). Consequently the finite prefix puts ≥1/(nZ) mass within 2/Z of x, after increasing n. The proof using the last bad bin works for every finite terminal prime cutoff. Its stopping target remains √Z, determined by spatial resolution. This proves the covering bound O_n(1/[h log(1/h)]) and the resulting σ-finiteness for E*.

## An exact finite list of possible binary words

For k≥1 put t=2^k and Z=10t. The longer prefix used above makes primality of Z unnecessary. Let Y=Z³ and Q=∏_(p<Y)p. For each dyadic cell I=[i/t,(i+1)/t], retain i when both tests pass:

1. There is x'∈I with |r_d−x'|≥1/[n d ceil(log₂(2d))] for every squarefree d≤ceil(√Z).
2. The finite distribution through p<Y puts mass ≥1/(nZ) in the closed 2/Z enlargement of I.

Both tests use rational comparisons. For the first, intersect finitely many unions of closed rational intervals. For the second, enumerate d|Q. The atom at r_d has weight M(Y)/φ(d). The logarithmic ceiling is found by comparing powers of 2. This is a computability construction with no runtime bound. Including both ends of each cell handles both conventions for a dyadic point.

Every x in a given uniform E* class lies in a retained cell for all large k. Conversely a retained cell has a single witness x' for all the finitely many separation tests. Its separation on d≤ceil(√Z) is at least a constant multiple of 1/[n d log(2d)]. Every contributing prefix atom lies within 12/Z of x', since the cell width is 10/Z. The separation and prefix proof, with fixed radius constant 12 and the same W=√Z, requires only the tested d≤ceil(√Z). Thus all the contributing atoms together have probability O_n(1/log Z). An atom belongs to at most two enlarged cells, because the total added width 4/Z is less than 1/t. Summing the mass thresholds bounds the number of retained words by O_n(2^k/k).

Given k, a machine with n fixed in its program computes this finite list in lexicographic order and decodes the binary rank of the word. A rank takes at most k−log₂ k+O_n(1) bits. This gives the asserted pointwise obstruction.

## An example on a Lebesgue-null set

Force binary digits in positions 2^(2^j) to be zero, j≥0, and fill the other digits with a Martin-Löf random fair-bit sequence. Every such x lies in a single effectively closed set of Lebesgue measure zero; in particular none is Kurtz random for Lebesgue measure. Nevertheless each such x satisfies the local-density dichotomy above. At lengths k_m=2^m the number of forced positions is at most log₂ m+1. The number of words with C(w|k_m)<k_m−m/2 is O(2^(k_m−m/2)); each eligible word has probability at most 2^(−k_m+log₂ m+1) under the free filling. The exceptional probabilities are O(m 2^(−m/2)), with an effective summable tail. Low plain complexity is computably enumerable, and the insertion positions are computable. The definition of Martin-Löf randomness, by grouping these events into tails, implies that only finitely many occur. Therefore the complexity excess over k_m−log₂ k_m grows at least as m/2−O(1).

This result uses the arithmetic covering estimate for μ. The ordinary theorem of Brattka, Miller and Nies about derivatives of all computable monotone functions at computably random inputs concerns a different class of inputs. The argument here gives the stated dichotomy for the sparse-zero class, leaving open the derivative at general rational or irrational centres. [Randomness and differentiability](https://www.cs.auckland.ac.nz/~nies/papersnew/BrattkaMillerNies_RandomnessDifferentiabilityTAMS.pdf)
