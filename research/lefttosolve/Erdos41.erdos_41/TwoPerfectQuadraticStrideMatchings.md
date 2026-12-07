# Two coprime quadratic strides with perfect matched fibers on every site

For every fixed k≥4 there are arbitrarily large n and ordinary integer B₃ sets A of n sites in [0,C_k n³] with two coprime moduli M₁,M₂ comparable to n² for which **every occupied residue class for either modulus has exactly two sites**. The resulting two perfect matchings form a disjoint union of alternating cycles of length exactly 2k. All quotient gaps in either matching have magnitude O_k(n). Thus at the genuinely critical diameter one can attain simultaneous full vertex coverage even for literal zero residues, with bounded gcd, without phase unions or deleting unmatched endpoints.

First take k even and take a prime p≡1 mod k, sufficiently large, and c∈F_p of order k. For k=4 arbitrarily large such primes already follow from elementary infinitude of primes congruent to one mod four; more generally Dirichlet's theorem gives them. On the nonzero field parameters act the involutions σ(t)=1/t and τ(t)=c/t. Their product rotates by c or c⁻¹. Omit the at most 2k solutions t²∈〈c〉; every other orbit has 2k points, uniquely parametrized as
```
t = c^j u^ε,     0≤j<k,  ε∈{+1,−1},
```
with one arbitrary representative u of that orbit. Use the same abstract 2k sheet symbols (j,ε) in every orbit. The two involutions act on sheets without depending on u. Regard each sheet as an edge between its unordered σ-pair and its unordered τ-pair. This gives exactly a simple cycle of length 2k, since the two involutions generate the orbit and the parts have degree two. Assign to the k different σ-pairs k distinct tags 4⁰,...,4^(k−1); write C(s) for the tag of the σ-pair of s. Assign tags independently in the same manner to the τ-pairs, denoting them by D(s).

Let [·]ₚ denote the least field representative. Fix a generator of F_p^× and let Z(t)∈[0,p−2] be the discrete logarithm of the canonical u. Put
```
X(t)=[t+1/t]ₚ + (3p)C(s),
Y(t)=[t+c/t]ₚ + (3p)D(s).
```
The first coordinate is σ-invariant, the second τ-invariant, and Z is invariant under the whole orbit. Choose an even B larger than 10(max X+max Y+p+1), and define
```
M₁=B²+B,        M₂=B²+1,       a(t)=M₁X(t)+M₂Y(t)+Z(t).
```
Both M's are Θ_k(p²) when the least admissible even B is used. Their gcd divides gcd(B−1,2)=1. With n=p−1−O_k(1) this gives the claimed diameter.

Equality of two integer triple sums gives ΔY+ΔZ=0 by reduction mod B, where the differences refer to the three coordinate sums and are all smaller than B in the needed combinations. Divide by B and reduce again to get ΔX=0, then ΔY=0 and ΔZ=0. Since 3p exceeds the full range of each three-term low-field sum, equality of X and Y sums separately gives equal tag sums on each side and equal low-field sums. The base-four tags determine each multiset of three σ-pairs and three τ-pairs. These endpoint multisets determine the multiset of three sheets: otherwise cancel common edges, orient one multiset forward and the other backward, and follow a directed cycle of length at most six, impossible in the 2k-cycle. In particular the sign multiset and the sum of signed exponents Σ εj agree in both triples.

The two low-field sums determine A=Σt and H=Σ1/t, because c≠1. The Z sums give equality of the products of the canonical u's. Since u=t^ε c^(−εj), the signed products P=∏t^ε agree as well. For three equal signs the product of all three parameters is known (use the inverse for three negatives), so their elementary symmetric functions are determined by A,H and their product. For two positive sites a,b and one negative site z the signed product is P=ab/z and
```
A+P=(a+z)(b+z)/z,         1+P H=(A+P)/z.
```
The numerator is nonzero. Indeed, if a positive-sheet parameter equals the negative of a negative-sheet parameter, then −1∈〈c〉 implies their canonical representatives lie in the same dihedral orbit. They must be equal, forcing u²∈〈c〉, excluded. Thus z is recovered from (A+P)/(1+PH), and a,b are recovered as an unordered pair from their sum and product. The remaining sign pattern reduces to this one by reversing every sign and replacing P by P⁻¹; the same cross-sign exclusion applies. This proves ordinary B₃ with repeated sites included.

Finally a congruence of two sites mod M₁ says (1−B)ΔY+ΔZ≡0 mod M₁. The chosen bounds make this an actual zero; then |ΔZ|<B−1 forces ΔY=ΔZ=0. Conversely those equalities imply the congruence. The same argument mod M₂ gives equality precisely of X,Z. The field identity t+c/t=t'+c/t' implies t'=t or t'=c/t, and t+1/t has the analogous alternative t'=1/t. The τ and σ partners keep both full tagged coordinates required in each congruence, and all retained actions are free. This proves the exact fiber assertions and injectivity of the integer sites.

For odd k≥5, enlarge the cyclic rotation subgroup to K=〈c,−1〉 of order 2k and omit all t with t²∈K. Choose one u per K-dihedral orbit and retain just the 2k parameters c^j u^ε in that orbit. This keeps n=(p−1−O_k(1))/2, with the same two internal involutions and the same cycle. A cross-sign antipodal pair now gives u₁u₂∈K. The canonical representatives are in the same K-dihedral orbit and hence equal; then u²∈K contradicts the deletion. All other decoding and divisibility arguments are unchanged. In either parity one may keep any chosen union of complete cycles. The prime number theorem in the fixed progression 1 mod k consequently gives a construction for every sufficiently large n divisible by 2k, with constants depending only on k.

The conditional decoder with two equal signs is essential here: knowing a signed product with a fixed negative parameter would not in general be equivalent to knowing the ordinary product. Its only exceptional case is a cross-sign antipodal pair, removed exactly by the free-orbit section. The original infinite B₃ lower-density problem remains open.
