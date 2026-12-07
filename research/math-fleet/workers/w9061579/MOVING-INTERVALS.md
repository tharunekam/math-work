# Growing intervals around terminating decimal slopes contain no A087597 indices

Write T(n)=n(n+1)/2 and let D take ordinary adjacent decimal digit differences. For a nonnegative index n put

    Δ(n) = min_{j≥0} |D(T(n)) − T(j)|.

**Theorem.** Fix any positive terminating decimal a, any constant C>0, a real number 0≤δ<1/3 and ε>0. For every sufficiently large k, every integer n in the interval

    |n − a·10^k| ≤ C·10^(δk)

satisfies

    Δ(n) > 10^((1−δ−ε)k).

In particular these entire growing intervals contain no indices of A087597 for sufficiently large k. At bounded distance from the centers, the distance to the nearest triangular output is 10^(k+o(k)). The exponent threshold here is ineffective. No assertion is made about the boundary δ=1/3. Earlier [fixed-polynomial exclusions](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/polynomial/RIGIDITY.md) establish the obstruction on the leading coefficient used below. The offset in this theorem varies arbitrarily from index to index, and the conclusion is uniform across each indicated interval.

## Exact three-block identity

Write a=2c·10^s, where s is an integer and c is a positive integer with 10∤c. This is obtained by normalizing the nonzero terminating decimal a/2. Put X=10^(k+s) and n=2cX+t. All fixed scale factors can be absorbed into the interval constant and into ε (prove the normalized bound with ε/2 if needed). With A=2c², b=c(2t+1) and L=t(t+1)/2, exactly

    T(n) = A X² + b X + L.

The lower block L is nonnegative for every integer t, including negative t. If |t|≤C' X^δ then |b|=O_c(1+|t|) and L=O(1+t²). Both are less than X/10 for all sufficiently large X uniformly in the band. For b>0 the three base-X blocks are A, b and L. For b<0 they are A−1, X+b and L. As t is integral, b cannot vanish. The last two blocks are padded to log₁₀X decimal digits. Write H for the top block and f for the leading digit of the middle one, respectively 0 and 9 in these two cases.

The middle block consists of copies of f followed by a suffix U of length at most the decimal length of |b|. In the negative case take U to be the padded last ℓ digits of 10^ℓ+b with ℓ the length of |b|. The bottom block starts with zeros. Let E be the edge value of the string fU, let u be the final digit of U and let V be the edge value of the string formed by prefixing a zero to L. Here the leading zero in this short string is intentional. Concatenating all edges gives the integer identity

    D(T(n)) = K X² + B X + V,
    10K = 10D(H) + |(H mod 10)−f|,
    10B = 10E + u.

Both 10K and 10B are positive integers. For B this follows directly: when f=0 the middle suffix represents b>0 and has a nonzero transition from its zero padding. When f=9, vanishing E would force every digit of U to equal 9, hence u=9. Uniformly B=O_c(1+|t|), V=O(1+t²), since the number of decimal places needed by each edge value is at most the length of its varying suffix.

For either sign, 8K is not a rational square. If 5∤c, then A ends in 2 or 8, and the boundary digit |(H mod 10)−f| is 2 or 8. Thus v₅(8K)=−1. If 5|c, then c ends in 5 and A ends in 50. For b>0 the top block ends in 50 and has boundary zero. For b<0 it ends in 49 and again has boundary zero. In both cases D(H) ends in 5, giving v₂(8K)=3. This calculation also gives K>0 in every case.

## Applying the S-adic Subspace Theorem

Work on either sign of b so that β=√(8K) is a fixed positive irrational algebraic number. Let q=2(10K), p=10B. Thus p/q=B/(2K), q is fixed, p>0 and p=O(X^δ). Completing the square in the exact block identity, or dividing the difference of squares by their sum, gives uniformly

    sqrt(8D(T(n))+1) = β(X+p/q) + O(X^(2δ−1)).

Indeed the difference of the squared expressions is 8V+1−β²(p/q)²=O(X^(2δ)), while their sum before squaring is comparable to X.

Suppose Δ(n)≤X^(1−δ−η) for infinitely many such n, with fixed η>0. For an odd integer y=2j+1 realizing that distance, |8D(T(n))+1−y²|=8Δ(n). The size of the discriminant gives y comparable to X and hence

    |qy−β(qX+p)| ≪ X^(−δ−η) + X^(2δ−1).

Use the integer vector (qy,qX,p). At the real place take the three linear forms Z₁−β(Z₂+Z₃), Z₂, Z₃. At 2 and 5 take the three coordinate forms. These systems are linearly independent. The real absolute value of qX, multiplied by its 2-adic and 5-adic absolute values, is bounded by the fixed integer q since X is a power of ten. The remaining finite-place factors are at most one. Therefore the product of all nine form values is

    O(X^(−η) + X^(3δ−1)).

Because δ<1/3 this decays by a fixed power. The maximum norm of the integer vector is comparable to X. The S-adic Subspace Theorem places all such sufficiently large vectors in a finite union of proper rational subspaces. In an infinite subsequence there would be a fixed nonzero rational relation a₁qy+a₂qX+a₃p=0. Divide by qX. The limits y/X→β and p/X→0 imply a₁β+a₂=0. Irrationality forces a₁=a₂=0. Since p>0, the relation then forces a₃=0, a contradiction. This proves the lower bound. The ordinary spacing of triangular numbers gives Δ(n)=O(X), which supplies the other side of the bounded-offset assertion.

The form of Schlickewei's theorem used here allows arbitrary integer coordinates, with their maximum norm on the right. See [Y. Bilu, The many faces of the Subspace Theorem, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf).

[Exact block checker](moving-bands.js) · [Finite controls](moving-bands.json). The controls test 29,088 instances for both signs of the offset, including centers divisible by 5. The large-k bound uses the Subspace Theorem and has not been formalized in Lean.