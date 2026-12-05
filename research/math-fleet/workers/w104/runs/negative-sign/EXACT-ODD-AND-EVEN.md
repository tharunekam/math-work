# The exact eventual differential uniformity of negative powers −a for a congruent to 1 modulo 4

Let a=2h−1≥5 with h odd, let n=(h−1)/2, and set q=2^m. Define x^(−a) to be zero at zero. Write P_i(X²+X)=X^i+(X+1)^i over F₂. For each root T of P_h, group the roots by the nonzero value y=T^(−h). Let A be the condition that every group has sum of its T-values equal to zero. Set B_m=2a−4 if A holds, a≡5 modulo 8 and m is odd. In every other case set B_m=2a. For every sufficiently large m,
    
    Δ_q(x^(−a)) = max(B_m, 2 + deg gcd(X^a+(X+1)^a+X^a(X+1)^a, X^q−X)).

The second entry counts the derivative fibre at one exactly. All polynomials in the gcd have binary coefficients. The cutoff q≥[(h+2)2^(a−1)a!]^2 works uniformly. In particular this yields an effective exact eventual answer including every odd and every even field degree for this infinite class of exponents.

For a=2^j−3 with j≥4, this simplifies to exactly **2a for even m and 2a−4 for odd m**, once m is sufficiently large. Thus the eventual maxima for x^(−13) are 26 and 22 respectively. The all-a sign algorithm and the proof of this infinite subfamily are separate. The supplied calculation for a≤513 finds an alternating geometric group just for 13,29,61,125,253,509. The general theorem does not assume that this bounded pattern continues.

## Folded monodromy and input lifts

For a generic output y and x distinct from 0,1, put V=1/(x²+x). The folded map is

    y=F(V)=V^a P_a(1/V).

It is monic of degree a, and has a zero of multiplicity h at zero and h−1 distinct nonzero simple zeros. The nonzero zeros come from physical reciprocal pairs of nonunity a-th roots of unity, as in x/(x+1). Infinity is totally tamely ramified, and the only ramification at output zero is tame of order h. Its inertia acts as an h-cycle with h−1 fixed tags.

The geometric group is primitive. In any nontrivial invariant system of equal blocks, if this cycle permutes some blocks, its one support orbit is a union of blocks, forcing a common proper divisor of a and h. If it fixes all blocks, the whole support lies in one block, larger than a/2. Both are impossible. The cycle form of Marggraff's theorem now makes the group h-transitive. Conjugate the cycle so the two supports meet in precisely one tag; their commutator is a three-cycle. The primitive group therefore contains A_a by Jordan's three-cycle theorem (also immediate by conjugating its support using h-transitivity). Thus its only possible geometric groups are A_a and S_a. This is the tame half-cluster argument used in the earlier W104 negative-power work.

For the input lifts x_i²+x_i=1/V_i, the reciprocal sum of all a generic roots is zero by F'(0)=0. Every proper nonempty subset has reciprocal sum with a simple pole somewhere on the geometric folded splitting curve. Replace the subset by its complement if necessary to make its size at most h−1, then use h-transitivity to arrange exactly one chosen tag among the h that vanish at output zero. There the tame splitting completion has degree h and each vanishing V_i is a uniformizer; the other selected tags are units. An Artin–Schreier difference cannot have an odd pole. This proves that the input flip subgroup over the geometric splitting field is exactly the space of even-parity vectors in F₂^a. The same reciprocal relation forces all arithmetic label permutations to have even total flips for any choice of lifts: the sum of the selected x_i has square plus itself zero and hence belongs to F₂. In particular adjoining the input lifts introduces no additional constants beyond the folded extension.

## Computing the sign field

For each λ in μ_h other than one, take x=1/(1+λ). Then T=x²+x=λ/(1+λ)^2, and λ and its inverse yield one tag. The n distinct T are all the roots of P_h. The finite nonzero critical values of F occur precisely there, since the derivative of x^(−a)+(x+1)^(−a) is (x^(−h)+(x+1)^(−h))² and x is an unramified coordinate at every such tag. The value there is y=(1+λ)^(2h)=T^(−h).

In the x-coordinate, the coefficients of u²,u³ in the expansion about x are

    A=(1+λ)^(a+3)/λ,   B=(1+λ)^(a+5)/λ².

Indeed −a≡3 modulo 4, so those two formal binomial coefficients are odd. Both local coefficients are nonzero. In local base parameter v around the branch value, v=A u²+B u³+… gives a quadratic Artin–Schreier character with simple-pole part A³/(B²v)=yT/v. To check this, subtract ((A/B)/u)²+(A/B)/u from A³/(B²v); the remainder is regular and hence an Artin–Schreier difference over the complete field with algebraically closed residue.

The quadratic character associated to the sign permutation is the sum of the local characters at the ramified physical tags, since these are disjoint transposed pairs even when their local quadratic fields intersect. Its coefficient of 1/v at the given y is y times the group sum of T. The inertia at zero and infinity is odd, hence sign-trivial. A geometric sign character unramified everywhere is trivial on the projective line. We conclude that the geometric group is alternating exactly under condition A.

When geometric monodromy is alternating, the sign of arithmetic Frobenius is determined at infinity. Take ζ^a=1: with the tame parameter y^(−1/a), the leading coefficients of the roots are the a-th roots of unity. Coefficientwise squaring acts on their labels in Z/a as z↦2z, with the even residues in increasing order followed by the odd residues in increasing order. Writing a=4t+1, the inversion count is 1+2+…+2t=t(2t+1), so the sign is negative precisely when a≡5 modulo 8. Composing with local inertia has even sign.

## Realization and upper bound

Over F_q the Frobenius coset on the tags contains the identity unless the geometric group is alternating and the indicated arithmetic sign is negative. When it contains the identity it also contains the identity on all input pairs, by the geometric even-parity flip subgroup. For negative sign the tag coset contains a transposition. Geometric flips allow all its a−2 fixed tags to carry unflipped input pairs, since parity can be corrected on the two moved tags. No odd permutation fixes more tags. Chebotarev for a regular geometric component and its Frobenius twists realizes each indicated element at an unramified output outside {0,1,∞} over all sufficiently large fields of the relevant parity. This means precisely B_m nonendpoint inputs are attained generically.

At any finite branch value in the alternating geometric case, at least two tags are lost compared to a generic fibre. An h-fold collision already loses h−1≥2; a lone quadratic collision, the only other possibility that would lose just one, would have transposition inertia and violate alternation. Thus no other fibre exceeds B_m except possibly the contribution of the two endpoints at output 1. In the case B_m=2a the degree bound suffices. The two endpoints contribute 2 at output 1, and the nonendpoints there are exactly the roots of the polynomial in the displayed gcd. This proves the formula.

For the stated common effective cutoff let M=2^(a−1)a!, an upper bound on the geometric Galois degree. At any finite nonzero branch all local geometric quadratic subextensions have only simple-pole characters, and the input lifts of nonzero unit tags are unramified. This local elementary 2-extension is weakly ramified and has different-to-degree ratio less than two. At infinity the input lifts split over the folded tame degree-a completion and the ratio is less than one. At zero pass to the tame degree-h completion; all reciprocal tags have at most a simple pole, so the elementary Artin–Schreier extension there has ratio less than two. Different transitivity bounds the total ratio there by 1+1/h. With at most n finite nonzero branch points Riemann–Hurwitz gives 2g−2≤M(2n+1/h) for the smooth full geometric component. Removing all branch values and output 1 deletes at most (n+3)M geometric points on each Frobenius twist. Hasse–Weil then gives a surviving rational point when sqrt(q)≥(h+2)M.

## The parity family

Take h=2^(j−1)−1. The nonunity λ comprise the multiplicative group of K=GF(2^(j−1)) minus its identity. As λ runs through these elements the distinct T run precisely through the nonzero elements of the trace-zero hyperplane in K. This vector space has binary dimension j−2≥2, so the sum of the elements is zero. All have T^(−h)=1. Condition A holds and a≡5 modulo 8. The fibre at 1 loses (h−1)/2≥3 tags to distinct quadratic ramifications. Even with the two endpoint inputs its size is at most 2a−4, establishing the exact parity formula.

At these exponents one can also compute the exact genus of the full geometric splitting component. Write L=j−1, h=2^L−1 and M₀=2^(a−1)a!/2. At infinity its tame inertia order is a. At zero the h vanishing V-roots have distinct leading coefficients forming a scalar multiple of μ_h on the tame uniformizer. Their reciprocal Artin–Schreier pole classes span a space of dimension L, since μ_h=GF(2^L)^*. All remaining local classes are regular. The degree over the tame completion is h+1, weakly ramified, giving total different-to-degree ratio 1+1/h−2/[h(h+1)]. At output one the quadratic classes have coefficients exactly the nonzero elements of an (L−1)-dimensional binary subspace and have simple poles; the input lifts at the finite nonzero tags split locally. This ratio is 2−4/(h+1). There are no other branch values. Riemann–Hurwitz now gives

    2g−2=M₀ [2−(3h+1)/(h(h+1))−1/a].

A simpler effective cutoff sqrt(q)≥2M₀+4 follows from this genus and deleting at most 3M₀ points on a twist. For the stated inequality the positive margin after removing 3M₀ is at least (2M₀+4)·2+1−3M₀, since 2g≤2M₀+2.

## Replaying the finite sign certificate

Write P=P_h and R=F₂[T]/P, a finite étale algebra of degree n. For j=0,…,n−1 take the algebra trace of T^(1−hj). This equals the sum over the roots of T weighted by (T^(−h))^j. A Vandermonde matrix on the distinct nonzero critical values shows that all n bits vanish exactly when every grouped sum vanishes. Running `node tag-sign.mjs 513` reproduces the finite records. The program uses the defining folded polynomial recurrence, performs arithmetic in R, and computes each trace directly as a multiplication-matrix trace. 

The eventual formula and local sign computation were independently reviewed in the W104 collaboration. The finite table is supplementary to the general proof.
