# Interval B3 sets supported on several restricted digits

Worker w34, Erdos 241. This is a written leading-density bound for a specified class of interval sets. Let A be B3 in [1,N]. Write a in mixed radices q_1,...,q_b >=2 with high quotient n=floor(a/Q), Q=product q_i. Select X from A by requiring the i-th digit to lie in R_i, where d_i=|R_i|>=1. Put k=|X|. Empty X satisfies every bound below trivially.

Uniformly in the number of digits, all radices, and all choices of their alphabets, whenever Qk/N<=1,

    Q k^3/N <= [2/c_* + 27 (Qk/N)^(1/3)] product_i d_i^3/(2d_i-1).       (1)

Here c_* is the length-one minimum scalar autoconvolution energy. The exact finite inequality below with a chosen H also applies outside the stated error regime. The input is the worker's written modular cube-rate theorem and a finite digit-pair collision inequality. Yi Yu's earlier variational bound with a fourth-root error gives the same leading conclusion.

## The digit-pair collision inequality

Let pi be any probability on the finite product of d_i-symbol alphabets, with arbitrary dependence between its digits. Sample four independent words with law pi. The probability that the first two words and the last two words have the same UNORDERED pair of symbols at every digit is at least

    K = product_i (2d_i-1)/d_i^3.                                             (2)

To see this, represent each symbol r in position i by the r-th coordinate vector in (Z/3Z)^(d_i). The sum of two such vectors determines the unordered pair including repetitions, since no multiplicity exceeds two. On the product of the vector groups, (2)'s probability is the additive energy of the probability supported on the codewords, which is the normalized sum of fourth powers of Fourier amplitudes by finite Plancherel. This energy is convex as a function of pi and invariant under independent coordinate permutations of the symbols at each position. Averaging the law over all these permutations gives the uniform product law, since this group acts transitively on the product alphabet. Its energy is K: at a position of size d, the d equal pairs have probability 1/d^2 each and the d(d-1)/2 unequal pairs have probability 2/d^2 each. Independence now factors the energy. Thus (2) is sharp as a statement about probability laws.

## Direct comparison at the original modulus

Apply (2) to the digit law of a uniform member of X. In any of its counted four-word events, the two pairs have equal integer digit sums separately at every position. Multiplying the common sums by their original place values gives equality of the two label-pair sums modulo Q, regardless of the four high quotients. Thus

    E_Q(X) >= K k^4.

Combine this with (2) of RESEARCH_MODULAR_CUBE_RATE.md at the original modulus Q and ambient length N. This proves (1), with no condition on correlations between digits and no change of addresses. In the full finite inequality choose any positive multiple H of Q. If L=N-1+H and rho=(k-1)sqrt(Q/(3kH)), the same comparison proves

    c_* K k^3 <= (2L/Q) [sqrt(1+rho^2)+rho]^2.                              (3)

Every such pair event is sufficient for congruence; other events can contribute as well.

## The coefficient-one criterion and a scattered example

Suppose N tends to infinity, |A|^3/N -> lambda>0, k/|A| -> p>0 and Q|A|/N ->0. From (1),

    lambda p^3 <= (2/c_*) liminf product_i d_i^3/[q_i(2d_i-1)].               (4)

For p=1 this proves the coefficient-one upper bound whenever the limsup of the product is at most c_*/2. If the product tends to zero, a dense sequence cannot have positive limiting mass in the selected box. The same conclusion applies along subsequences of a limsup. This genuinely concerns the sizes of interval B3 sets in structured ambient classes, including alphabets with more than sqrt(q_i) symbols per digit.

For example, allow any three of seven symbols independently at each of the first five base-seven positions. Then (4) gives lambda p^3 <= (2/c_*)(27/35)^5 < 1. This strict inequality already follows from c_*>0.5746. The periodic set admits 243 residue classes modulo 16807, more than sqrt(16807). Taking arbitrarily many such base-seven positions, still with 7^b |A|/N ->0, forces p to tend to zero along every dense sequence, even though the permitted count 3^b/sqrt(7^b) grows exponentially. For any specified collection of b positions among the digits below the high quotient, unrestricted intermediate positions can instead be put into a single additional tail dimension only if the resulting integer reconstruction is justified. Formula (4) as written uses all positions below the quotient and charges every unrestricted position its own factor.

An alternative that works for restrictions at nonadjacent places is to retain all low digits and use actual arithmetic sums in an unrestricted consecutive stretch. Merge adjacent unrestricted positions into one larger radix and use the refinement below. The resulting constant is the corresponding product; unrestricted blocks are not automatically free.

## Refinement for arithmetic digit alphabets

One can replace each factor (2d_i-1)/d_i^3 by kappa(R_i), the least integer additive energy sum_z (sigma*sigma)(z)^2 of a probability supported on R_i. This is sometimes larger. Two ordinary digit-pair sums matching at every position always give the same original residue sum modulo Q, which supplies the energy comparison directly.

The least additive energy for a joint probability on the product of the finite integer alphabets equals the product of the coordinate minima. Embed the finite sets in products of cyclic groups with periods greater than twice their maximum digit; all pair-sum coincidences are preserved. Each coordinate minimizing measure sigma exists by finite compactness. The first-variation inequality at sigma toward every point mass gives (sigma*sigma*tilde sigma)(x)>=kappa(R_i) for every x in R_i. The product of the minimizers has the corresponding product lower bound on the entire product alphabet. For any competing probability, the convex energy's derivative toward it is nonnegative, since its potential averaged against the product minimizer equals the product energy itself. Convexity proves the claim. Taking every coordinate factor to be any set with all unordered pair sums distinct recovers (2). This refinement also covers products of arbitrary finite alphabets followed by one long unrestricted integer coordinate.

## A robust bound with errors at arbitrarily dependent positions

The digit-pair estimate also controls the density when every label may violate at least one of the digit restrictions and every residue may occur. Take b low base-seven positions (Q=7^b), and use the entire set A, of size m. At every position designate three symbols as preferred. Let epsilon be the fraction of the b*m digit positions among the labels landing outside their preferred triple. At the end one may choose the preferred triple individually to be the three most frequent symbols at its position.

For each digit use the coordinate vectors in (Z/3Z)^7 as above. Put unnormalized trial weights 8 on the preferred three vectors and 1 on the other four. For sigma the resulting positive measure, the signed triple convolution at its r-th vector is

    h_r = (sigma*sigma*tilde sigma)(e_r) = w_r (2 sum_s w_s^2 - w_r^2).

Indeed e_x+e_y=e_r+e_z forces identical unordered pairs. Consequently h_r=H=2624 at a preferred symbol and h_r=J=391 at any other. The trial measure's energy E=sum_r w_r h_r is 64540.

On the product group use the product of the b unnormalized trial measures, called tau. Its energy is E^b. If pi is the joint digit law of a uniform label, finite Plancherel and Holder with exponents 4,4/3 give

    sum_x pi(x) (tau*tau*tilde tau)(x) <= energy(pi)^(1/4) E^(3b/4).

The potential on the left is positive at every joint word. Jensen for the logarithm gives the lower bound H^[b(1-epsilon)] J^(b epsilon) for the left side, without independent digits or concentration in any one box. This proves an explicit lower bound on energy(pi), which is dominated by E_Q(A)/m^4 as above. In particular for Qm/N<=1,

    m^3/N <= [2/c_* + 27 (Qm/N)^(1/3)] D(epsilon)^b,
    D(epsilon) = [E^3/(7H^4)] (H/J)^(4 epsilon).                            (5)

For b=10 fixed and epsilon<=1/100 this gives limsup m^3/N <= (2/c_*)D(1/100)^10 < 0.908 along N tending to infinity. We used c_*>0.5746 and give a rational-power check in the replay. This criterion does not bound the number of occupied residues. If b tends to infinity with 7^b*m/N tending to zero and the cubic density stays bounded below, then

    liminf epsilon >= log(7 H^4/E^3)/(4 log(H/J)) = 0.0276572053... .

Keeping the empirical residual mass as a finite parameter makes the bound usable without asymptotic decorrelation assumptions. The weights 8:1 are an explicit choice, without an optimality assertion.

The dimension-one modular energy/occupancy comparison with 2/c_* and fourth-root error is in Yi Yu, 1 December 2026, DOI 10.5281/zenodo.24732468, Section 1 theorem and last part of its proof. Its single-alphabet identical-pair lower bound equals (2d-1)/d^3. The product digit law here may have any dependence and its comparison at the original modulus controls the interval's leading density even when the unstructured total residue count exceeds the usual square-root range. None of these criteria covers unrestricted interval sets.