# Exact signed coverage by B3 sets in finite abelian groups

Worker w34 / Erdos 241. Written proof, 2026-12-05 UTC. This manuscript concerns a finite auxiliary question. It does not establish the asymptotic interval theorem. Constituent results have different Lean verification statuses, recorded in the worker checker receipts.

**Theorem.** Let G be a finite abelian group and let A be a B3 subset, meaning that equal three-term sums of elements, allowing repetition, have equal summand multisets. If |A|>=4, then A+A-A is a proper subset of G. The cutoff is sharp. Perfect coverage occurs for cardinalities 1, 2 and 3.

This is the fixed h=3 case of perfect B_h sets defined using signed simplex difference tilings by M. Kovacevic and V. Y. F. Tan in *Improved Bounds on Sidon Sets via Lattice Packings of Simplices*, sec. 3.1, https://arxiv.org/abs/1610.01341. Translating one label to zero makes the signed support the image of the integer simplex difference Delta_2-Delta_1, injectively on its coefficient vectors by B3. Full coverage makes this a fundamental set of representatives for the kernel. The case of cardinality four also appears in M. Kovačević's dimension-three lattice classification, https://arxiv.org/abs/2607.21037. Scott Schubr's *Maximum anticodes and balanced-anticode tilings in the root lattices A_n*, public edition 2 (3 December 2026), Theorem 8.1, p. 19, excludes diameter-three translational tilings in every rank n=3 through 8. With n=m-1, this includes m=4 through 9 and permits general translation centers. The theorem here applies to lattice tilings for every m>=4. Schubr's all-rank diameter-three extremal-size results concern anticode cardinality. Primary text: https://research.luminaryoddities.org/maximum-anticodes-balanced-anticode-tilings-root-lattices/v/2/files/Anticodes_Root_Lattices.pdf . The example for cardinality three appears in Kovacevic and Tan, *Codes in the Space of Multisets*, Example 1, https://arxiv.org/abs/1612.08837. No general literature priority is claimed here.

## The identity and reduction modulo an odd prime

Suppose henceforth that A+A-A=G. Write m=|A|, M=|G|, a=1_A and J={2x-y:x,y in A}. The map (x,y)->2x-y is injective by B3, including the case x=y. The signed triple multiplicity g(t) is 2m-1 on A. Away from A it is two or one according as its unique unordered positive pair consists of distinct or repeated labels. Indeed equality of signed values away from A gives a three-multiset equality after moving the negative entries across, which fixes both the negative label and the unordered positive pair. Hence, with unnormalized convolution,

    g=a*a*tilde a=2*1_G-1_J+(2m-2)a,
    M=m(m^2-m+2)/2.                                                   (1)

For a character chi write F_chi=sum_{x in A} chi(x), Q_chi=F_chi conjugate(F_chi), c=2m-2. Fourier transforming (1) gives, for all nonprincipal chi,

    F_(2chi) conjugate(F_chi)=(c-Q_chi)F_chi,
    Q_(2chi)=(Q_chi-c)^2 whenever F_chi!=0.                            (2)

Characters add by multiplication of their values. All terms in (2) are algebraic integers in a fixed cyclotomic field. If alpha has p-power order, reduction modulo a maximal ideal above p sends every value of alpha to 1: in a field of characteristic p the only p-power root of unity is 1. Consequently the reductions of F_(theta+alpha), F_(2theta+2alpha) and their conjugates equal those for theta and 2theta, respectively. For the conjugates, reduce the sums of inverse roots directly.

We use this observation repeatedly for odd p dividing m. If Q_theta and Q_(2theta) both reduce to zero, then F_(theta+alpha) must vanish in characteristic zero for a nonprincipal theta+alpha. Otherwise reducing its exact recurrence (2) gives 0=4 in characteristic p. In particular **all nontrivial characters supported on the odd primes dividing m have zero amplitude**, provided their order divides the corresponding primary part of G. Induct on the number of distinct primes dividing the order, stripping the entire p-primary component at each step. If theta is principal, its amplitude m reduces to zero. Otherwise theta and 2theta are nonprincipal characters on fewer primes because their orders are odd.

We also use the following elementary facts. On a finite quotient, vanishing of every nonprincipal Fourier coefficient makes the label multiplicity constant by Fourier inversion. B3 implies B2 by padding with one label, so all nonzero ordered differences of distinct labels are different. In particular a B2 subset of a group of size L with b labels satisfies b(b-1)<=L-1. Equality (1) can be multiplied pointwise by a group coordinate, or by its square in a finite prime field, and then summed over a specified fiber. Each integer coefficient here acts by repeated addition.

## Odd m at least five

The numbers m and (m^2-m+2)/2 are coprime for odd m. Decompose G=B times C into Hall factors of these orders. All nonprincipal characters on B vanish by the odd-prime argument, so exactly one label occurs over each b in B. Write it (b,f(b)).

Put T=sum_{b in B}f(b) in C. In the B-fiber over b, the sum of C coordinates weighted by g equals mT, by freely choosing the two positive labels in B and thereby fixing the negative label. The 1_J term sums to T because the doubling map is a permutation on B: its sum is sum_x [2f(x)-f(2x-b)]. The constant term 2 sum_{y in C} y is zero by inversion. Thus

    (m+1)T=(2m-2)f(b).

All f-differences are annihilated by 2(m-1), and these differences generate C. For example every t in C occurs among the signed values over a fixed b, whose difference from f(b) is a sum of f-differences. Every odd prime dividing |C| would therefore divide m-1. This contradicts 2|C|=m^2-m+2, which is 2 modulo such a prime. Hence C is a 2-group of order >1.

Choose a character of order two on C. Its real sum k is an odd integer and nonzero. Applying (2) in its first form gives k^2=m-2; replace k by |k|. Thus (m-k)(m+k)=2|C| is a power of two. Both factors are even and greater than two since k>=3 and m=k^2+2. Their difference 2k is not divisible by four, contradicting the fact that both powers of two would be divisible by four.

## Cardinalities divisible by four

For 4|m, C_0=(m^2-m+2)/2 is odd and coprime to m. Again write G=B times C with |B|=m and |C|=C_0. We first prove that all nontrivial 2-power characters on B vanish. At order two a nonzero integer amplitude would have square m-2=2 modulo 4, impossible. For a character chi of order 2^s with s>=2, all nonprincipal powers of 2chi vanish by induction on s. The counts of A in the residue classes of the 2^{s-1} roots under 2chi are therefore uniform, with each count m/2^{s-1} even (2^s divides |B|=m). If n_r denotes the counts for chi itself, n_r+n_(r+2^{s-1}) is even. Pairing opposite roots in F_chi proves that F_chi is twice a cyclotomic integer. If it is nonzero, (2) and F_(2chi)=0 give Q_chi=c=2m-2. Thus (2m-2)/4 would be a rational algebraic integer, contradicting m even.

Next strip odd primes dividing m by the earlier reduction, admitting a 2-primary component at the end. For every nonprincipal smaller character the corresponding amplitude is zero by induction, and if a double is principal its amplitude is m and reduces to zero at p. This kills all nonprincipal characters on B. Hence again A is a graph (b,f(b)).

Doubling need not permute B in this case. The same coordinate sum gives instead

    (2m-2)f(b)=(m+2)T-sum_{x in B}f(2x-b).

The last sum depends only on the coset of b in B/2B. Since gcd(2m-2,|C|)=1, f is constant on each such coset. If 2B were nontrivial this would put a full translate of 2B times {0} in A, contradicting B2, since h+h=0+2h for any nonzero h in that subgroup. Thus 2B=0. The last sum is now mf(b). The differences of f are killed by 3m-2. But 18|C|-(3m-2)(3m-1)=16 and |C| is odd, so 3m-2 is coprime to |C|. This contradicts generation of the nontrivial group C by those differences.

## Cardinalities m=2b with b odd and b>=3

Now G=B times C with |B|=b and |C|=m^2-m+2; the orders are coprime. Vanishing on the odd factor B gives two labels over each r in B. Their distinct C-coordinates are x_r and y_r.

**C has no odd prime divisor.** Suppose p is an odd divisor and project C onto the additive group F_p. Write s_r and t_r for the sums of the first and second powers of the two projected coordinates over r, with multiplicities. Weight (1) by the projected coordinate and sum over the fiber r. The constant term gives a value independent of r. In the g term all first-coordinate label choices occur a constant number of times in each slot. In the J term the negative B-index is 2i-r for positive index i, a permutation because b is odd. Thus (2m-2)s_r is independent of r. Since p divides m^2-m+2 and p is odd, p does not divide m-1. Hence every s_r is equal.

Weight (1) by the square of the projected coordinate instead. For g, fix two positive indices i,j and the negative index l=i+j-r. Summing the square over the eight label choices gives

    4(t_i+t_j+t_l)+4(s_i s_j-s_i s_l-s_j s_l).

The sum in i,j is independent of r. For J, at indices i,j=2i-r, the sum of (2x-y)^2 over its four ordered choices is 8t_i+2t_j-4s_i s_j. Its sum in i is independent of r because the s_i coincide and doubling permutes B. The 2*1_G term also has constant second moment per fiber. Consequently t_r is constant. Over F_p the sum and the sum of squares determine a two-element multiset via its quadratic polynomial, since 2 is invertible. The entire set A projects onto at most two residues in F_p. Their signed support has size at most four, contradicting coverage if p>=5. The prime 3 never divides m^2-m+2, by checking the three residues of m modulo 3. Thus C is a 2-group.

**Every order-two character on C vanishes on average.** Fix one, denoted by xi, and write k=F_xi. If k!=0, then k^2=m-2 by (2). View the two signs in each B-fiber as a function sigma(r)=xi(x_r)+xi(y_r). For every nonprincipal character beta on B, F_(2beta)=0, so any nonzero F_(xi+beta) has Q_(xi+beta)=c by (2). All these amplitudes are nonzero. Indeed strip one p-power component of beta at a time, p an odd divisor of b. The base Q_xi=k^2=m-2 is -2 modulo p. At later stages the previously obtained Q is c=2m-2, also -2 modulo p. Cyclotomic reduction then ensures the next squared modulus is nonzero. Parseval on B gives

    sum_r sigma(r)^2 = [k^2+(b-1)c]/b=4(b-1).

Since sigma(r) is 0 or +/-2, precisely one pair has opposite signs. Thus the total number of + labels is odd. That number is (m+k)/2, so k=0 modulo 4 because m=2 modulo 4. Taking |k|, the two factors m-k and m+k of |C| are each 2 modulo 4. They are both greater than 2 because k is nonzero divisible by four and m=k^2+2. A power of two cannot have such a factor. This contradiction proves F_xi=0 for every nonprincipal order-two character on C.

**Each pair has opposite signs for every such character.** For a fixed xi of order two, all F_(xi+beta) vanish. Strip odd primes from beta as before. In the base the first amplitude is F_xi=0 and that of 2xi is m, zero modulo p. At later stages the reduced first amplitude vanishes by induction and the reduced doubled amplitude belongs to B, where it is zero or m. The recurrence would give 0=4 otherwise. Fourier inversion on B now yields sigma(r)=0 for every r.

Two independent order-two characters would both take the value -1 on x_r-y_r, whereas their nonprincipal product would take the value +1 there. Thus C has exactly one nonprincipal order-two character. Being a finite abelian 2-group, C is cyclic and |C[2]|=2.

Write f(r,e) for the C-coordinate of the unique label over r with parity e in C/2C. Project the signed identity onto B times Z/2, weighting by the C-coordinate itself. For fixed e, the constant full-support contribution 2 sum_{y of parity e} y is independent of r. The g contribution is m times the sum of all label coordinates, since there is one label per B times Z/2 point. For J the negative index is 2x-(r,e), so summing the negative coordinates is also independent of r at fixed e, by oddness of B. It follows that (2m-2)(f(r,e)-f(r',e))=0 for every r,r'. Since m-1 is odd and C is a 2-group, all f(r,e) at a fixed e belong to a single coset of C[2]. The b distinct labels of one parity now form a B2 set in a translate of B times C[2], of order 2b. Its difference count requires b(b-1)<=2b-1, impossible for b>=3.

## The boundary cases and the interval problem

For one label take the trivial group. Two labels {0,1} in Z/4 have four different unordered triple sums and cover Z/4 by signed triples. For three labels use {(0,0,0),(1,0,1),(0,1,2)} in (Z/2)^2 times Z/3. The first two coordinates fix the parities of the two nonzero-label multiplicities j,k. Among j+k<=3 with fixed parities the possible offsets from the minimal pair are (0,0),(2,0),(0,2), with distinct values of j+2k modulo 3. Thus the ten unordered triple sums are distinct, and the injective signed count |A+A-A|=m(m^2-m+2)/2 gives all 12 group elements.

An independent search on all seven abelian groups of order 96 also excluded the m=6 case. None of the case arguments above use that search or the Ramanujan-Nagell theorem. At m>=4 the finite result improves the pure cardinality packing bound to M>=m(m^2-m+2)/2+1. A single omitted value does not give a leading density improvement on [1,N].
