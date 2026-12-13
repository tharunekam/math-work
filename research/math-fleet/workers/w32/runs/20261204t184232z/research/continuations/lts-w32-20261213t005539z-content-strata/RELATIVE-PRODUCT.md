# Exact relative-product palette and quadratic obstruction for dense central masks

This strengthens the positive central-mask family of SUBPOWER-OBSTRUCTION.md, independently of the subpower bound. It applies even to growing multiplier radii, provided the selected primes exceed r^2 and there is a common-central radial lock for every pair of mixed labels. In particular the full sparse word sets of weight <=t with s>2t have this lock.

Let the Gaussian base g_a use factors p,pi^2,bar(pi)^2 for the tags 0,+1,-1. Let the word sets W_A,W_B have cardinalities H_A,H_B, be closed under simultaneous negation in their own coordinates, and contain the zero word. Let the nonzero multiplier sets S,T be conjugation invariant and inside the disk of radius r, with every selected prime >r^2. Assume equality of any two complete mixed labels forces equality of the two respective radial indices s=N(h), t=N(k) (the common-central content criterion gives this). Define

    C(S,T) = # distinct triples (N(h),N(k),h*conjugate(k)),
    C0(S,T) = # distinct triples (N(h),N(k),Re(h*conjugate(k))).

Then the EXACT complete attained palette is

    K = ((H_A H_B - 1)/2) C(S,T) + C0(S,T).                 (3)

Proof: write alpha=g_a h, beta=g_b k. The normalized label Q*N(h)+P*N(k)-2 Re(alpha*bar(beta)) is exact. Equal labels have equal radial indices by hypothesis, and hence equal real part and modulus of alpha*bar(beta). Two complex numbers with those values are equal or conjugate. The selected-prime Gaussian valuations of alpha*bar(beta) identify the two word tags, since all multiplier norms are below every selected prime and the prime sets of the two colors are disjoint. Conjugation negates both tags. Thus distinct tag-pair orbits under simultaneous conjugation give disjoint actual palettes. For a representative noncentral tag pair, equality after conjugation would negate some nonzero tag and is impossible within that representative. Equality is precisely equality of the three relative-product entries counted by C. Its conjugate pair has the same labels by conjugation invariance of S,T. The unique fixed pair (zero,zero) has real base factors, so equality is precisely equality of the three entries counted by C0. This proves (3). The formula is for actual labels, not just potential signature counts; radial locking and unique Gaussian factorization are both necessary parts of the proof.

For the full Gaussian multiplier disk S=T=T_r and m=|T_r|, the relative-product count is uniformly quadratic:

    C(T_r,T_r) >= m^2/15552, hence K >= n^2/31104 when H_A=H_B and n=H_A*m.

Proof by exact collision energy. Two ordered multiplier pairs (h,k),(h',k') have equal triple iff there is a rational Gaussian unit rotation rho=h'/h with N(rho)=1 and h'=rho h, k'=rho k. Express rho=a/b in reduced Gaussian terms. Equality N(a)=N(b) and coprimality imply a is an associate of bar(b): no inert or ramified prime can divide b, and at each split prime b uses at most one orientation while a uses the conjugate orientation to the same power. For fixed b at most four numerators are possible. The number of h in the disk with rho h integral is exactly the number of nonzero Gaussian lattice points in the disk of radius r/sqrt(N(b)), by b|h and norm preservation. It is zero if N(b)>r^2 and at most 9r^2/N(b) otherwise. Consequently the energy E (ordered equal-signature pairs) is at most

    4*81*r^4 sum_{b in Z[i], b!=0} 1/N(b)^2 <= 3888 r^4.

The sum is at most sum_{j>=1} 8j/j^4 <=12 by supnorm shells and the integral test. For integer r>=2, m>=4 floor(r/2)(floor(r/2)+1)>=r^2/2, so E<=15552m^2. Cauchy-Schwarz applied to signature multiplicities gives C>=m^4/E>=m^2/15552. The r=1 case is immediate. Since for fixed radial indices and real part there are at most two possible imaginary parts, C0>=C/2; (3) gives K>=H_A H_B*C/2, proving the displayed quadratic lower bound. The large constants are not optimized. A positive-density variant applies to arbitrary multiplier masks of cardinalities comparable to r^2, using the same energy upper bound. This excludes growing full multiplier disks too, under the prime and radial-lock assumptions. It does not treat sparse multipliers of vanishing physical density, nor cases without radial locking.

The exact energy can also be computed independently: choose b=x+iy with x>0,y>=0 as the unique representative of a unit orbit. The reduced condition gcd(b,bar b)=1 is equivalent to gcd(x,y)=1 and opposite parity (common factors would divide 2x and 2y). Thus

    E = 4 sum_{x>0,y>=0, gcd(x,y)=1, x+y odd, x^2+y^2<=r^2}
            (# nonzero Gaussian points of norm <= floor(r^2/(x^2+y^2)))^2.

The multiplier-energy.js experiment compares this exact reduced-denominator count with direct signature-group energy for ten multiplier disks and derives every previously enumerated sparse full palette from (3), including all 3482 beyond-dihedral savings. The eight finite sparse cases had no observed radial conflicts; the sufficient universal condition s>2t need not hold for each finite case, but exact enumeration verifies the required lock for those cases. The energy formula is a separate arithmetic calculation, not an external reviewer. No unrestricted root progress is claimed; the extra finite palette compression comes from shared rational rotations of multiplier pairs, not cross-tag sharing.
