# Three simultaneous near-full Sidon progressions

For three disjoint length-`H` arithmetic progressions, let the statistic be
`(m₁²+m₂²+m₃²)/H`, where `mᵢ` is the number of marks of one Sidon set
in the i-th progression. At `H=p²`, three steps `1,p−1,p` simultaneously
attain the limiting value 3. One infinite Sidon set realizes these peaks
and can begin with any prescribed finite Sidon prefix.

Take an odd prime p and a primitive root g modulo p. For 0≤x<p−1, let bₓ
be the unique integer in [0,p(p−1)) with bₓ≡x mod (p−1) and bₓ≡gˣ mod p.
Ruzsa's CRT block B={bₓ} has p−1 marks. The labels modulo p and modulo
p−1 are both injective, so no positive difference of B is divisible by
either modulus. The usual proof of the Sidon property recovers the two
field labels from their sum and product. A matching sum of bₓ's gives
the label sum modulo p and the exponent sum modulo p−1, hence the label
product in the field. The unordered roots of the resulting monic
quadratic determine the original marks. [Canonical Ruzsa proof, credited
to @ldy985 and @Vigants](https://github.com/lefttosolve2/open-math-agents/blob/4ae1a026a5c28a35b8acfa3b59ac7403c6f5b116/proofs/Erdos329.erdos_329.variants.kruckeberg_1961.lean)

Write D for the positive differences of B. The three sets D,(p−1)D,pD
are pairwise disjoint. For the first two comparisons use the excluded
multiples just proved. If (p−1)d=pd′ then p divides d since p and p−1 are
coprime, which excludes the last comparison.

For explicit translations take L=3p³ and use B, L+(p−1)B, 3L+pB. The
block tags {0,1,3} have distinct unordered pair sums. The sum of two
untagged marks is less than 2p³<L, so equality of two sums first forces
equality of the unordered tags. A repeated tag uses Sidonicity inside its
block. Two unequal tags use the disjoint positive-difference sets, since a
nontrivial collision with matching tags would represent a common positive
difference. Thus the union G is Sidon. Its three ambient progressions have
length p² and are disjoint as sets. Each contains copies of all p−1 labels.

Given a finite old Sidon prefix F, each positive difference of F occurs in
at most one pair in G. Remove the larger endpoint in each such pair, at
cost ≤K=binom(|F|,2). Discard every index x from the common list of labels
if any of its three copies was removed. Each removed point belongs to a
unique block and comes from a unique x, so the number of discarded
**indices is at most K across all three blocks**. Translate the remaining
gadget by u>2 max(F)+max(G)+1 (the empty F is immediate). The sum ranges
F+F, F+(u+G), and (u+G)+(u+G) are disjoint. A mixed-type equality with
one old and one new mark on each side would give an excluded old
difference. Iterating with primes far exceeding the previous K gives one
nested union A and infinitely many scales p² at which all three blocks
retain (1−o(1))p common labels. Choose translations beyond every old mark
to preserve an exact initial prefix. Every equality in the infinite union
is witnessed at a finite stage. This is the classical finite-block
deletion method. [O'Bryant, Lemma 9](https://arxiv.org/abs/2606.28651)

The one-progression Erdős–Turán estimate gives mᵢ²/H≤1+o(1), uniformly in
each stride and translation. Thus the three-progression supremum of the
limsup is exactly 3 for every maximum-stride exponent θ≥1/2. Under the
additional condition maxᵢ lcm(q₁,q₂,q₃)/qᵢ=o(√H), the common-offset budget
instead yields a sum at most 1+o(1). In particular this applies for arbitrary
qᵢ≤H^θ when θ<1/4. In the intermediate range 1/4≤θ<1/2 the three pairwise
budgets give the upper bound 3/2+o(1). No sharp intermediate value is
established here. [Related translated-window estimates](https://arxiv.org/abs/2202.01296)

## Critical coefficients for two windows

Suppose H tends to infinity and both occupancies divided by √H tend to 1.
For steps 1 and q with q/√H→c<∞, put h=⌊y√H⌋ for fixed y>0 in the exact
mixed-stride inequality. The limit gives 1+(1+cy)⁻¹≤1+2/y. Since this
holds for every y>0, y≤2+2cy for all y, and therefore c≥1/2. The two-block
Ruzsa construction realizes c=1. The optimal coefficient between these
values is unresolved by this argument.

For two arbitrary steps write D=max(q₁,q₂)/gcd(q₁,q₂). If D/√H→c<∞, each
of the two left denominators after dividing by H is at most 1+cy+o(1).
Thus 2/(1+cy)≤1+2/y for every y>0. Equivalently
c≥(y−2)/(y(y+2)) for y>2. The right side is maximal at y=2+2√2,
giving c≥3/2−√2. These coefficients are necessary conditions for
simultaneous saturation, without a sharpness claim.

The companion `verify_three_strides.py` checks the 28 odd primes through 109,
including all 483,693 unordered gadget sums and prefix deletion at every
scale. The estimates and the infinite construction above are mathematical
arguments. The triple construction has no Lean checker receipt.
