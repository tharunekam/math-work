# OEIS A401119: disjointness of the candidate Kasami families

Status: ordinary mathematical arguments, not Lean checker receipts. The
registered statement is attributable to @max-otc. These arguments address
orbit counting and do not establish the Kasami differential-uniformity
upper bound or classification of all admissible exponents.

Let n=2m, m odd >=7, M=4^m-1. Write Gold exponents G_h=4^h+1 and Kasami
exponents K_h=4^(2h)-4^h+1, where 1<=h<m and gcd(h,m)=1. All exponents
in a modular base-4 exponent below are read modulo m. Frobenius orbit
equality is multiplication by a power of 2 modulo M. Inverse exponents are
ordinary multiplicative inverses of units modulo M.

## A digit uniqueness observation

For a multiset of residues i in {0,...,m-1}, form the integer sum of 4^i
with multiplicity. If every multiplicity is at most 3, this is already an
ordinary base-4 numeral. If the total number of terms is strictly less
than 3m, then the numeral is strictly less than M: at least one digit is
less than 3, and M has all m digits equal to 3. Consequently congruence
of two such numerals modulo M implies equality of every multiplicity.

## Kasami versus inverse Gold

Suppose K_h G_j = 2^t modulo M. Reducing modulo 3 shows t is odd, since
K_h=1 and G_j=2 modulo 3. Write t=2s+1. On expanding the product and
moving the two negative terms to the right, the digit multisets are

    left  {0, 2h, j, 2h+j}
    right {h, h+j, s, s}.

The left multiplicities are at most two because 2h and j are nonzero;
the right multiplicities are at most three because h differs from h+j.
Both multisets have four terms and hence coincide digitwise. The duplicate
at s on the right forces a left collision, so j=2h or j=-2h modulo m.
Both cannot hold: then m divides 4h, impossible for odd m>=7 and h a unit.

If j=2h, cancel both copies of 2h. This gives the two-element multiset
identity {0,4h}={h,3h}; since h is nonzero, 3h=0. If j=-2h, cancel both
copies of 0. Then {2h,-2h}={h,-h}, forcing h=0 or 3h=0. Each alternative
contradicts m>=7 and gcd(h,m)=1. In fact this argument already works for
odd m>=5. It also separates inverse Kasami from ordinary Gold, since a
product of two exponents is symmetric.

## Kasami versus inverse Kasami

Suppose K_h K_j = 2^t modulo M. This time reduction modulo 3 makes t even;
write t=2s. Expanding and moving negatives gives digit multisets

    left  {0, 2h, 2j, 2h+2j, h+j}
    right {h, j, 2h+j, h+2j, s}.

On the left the four corners {0,2h,2j,2h+2j} have multiplicity at most
two, and adding the center gives at most three. On the right, if h != j,
both pairs {h,j} and {2h+j,h+2j} consist of distinct indices. If h=j,
the four indices are two copies each of h and 3h, with h != 3h since m
is odd and h a unit. Including s therefore gives maximum multiplicity
three. Both sides have five terms, less than 3m, so all digits agree.

Summing the five indices separately modulo m yields 5(h+j)=4(h+j)+s,
hence s=h+j. Cancel that common occurrence. Because 0 occurs on the
left among the four remaining indices, the right has h=0, j=0, 2h+j=0,
or h+2j=0. The first two are excluded and the latter two exchange by
symmetry. Set j=-2h; cancelling matched occurrences of 0 and -2h gives
{2h,-4h}={h,-3h}. Thus h=0 or 5h=0, again impossible for m>=7 and a
unit h. The exceptional modulus m=5 is intentionally outside this step.

## Ordinary Kasami orbit count and elementary separations

Let k=2h, so the unreduced exponent is d_k=2^(2k)-2^k+1. The congruence
2^(2k) d_(n-k) = d_k modulo M identifies k with n-k. Use the representative
0<k<n/2 (the midpoint is excluded since gcd(k,n)=2 and n>=6). Then d_k
is less than M and has exactly k+1 ones in binary: an isolated low bit
and a consecutive block of k ones starting at position k. Frobenius
rotation preserves Hamming weight, so different small-index Kasami orbits
are distinct. Hence the gcd-two index set, which has phi(m) elements,
gives phi(m)/2 ordinary Kasami orbits. All those weights exceed the two
ones of a Gold exponent, and are below n-1, the weight of the single
ordinary inverse exponent 2^n-2. Inversion is an involution on unit
Frobenius orbits; it transports these separations to their inverse
families. Together with the two digit arguments above, this identifies
the expected distinct candidate families. Positive admissibility of every
Kasami candidate and exclusion of all other admissible exponents are
separate obligations for the registered theorem.
