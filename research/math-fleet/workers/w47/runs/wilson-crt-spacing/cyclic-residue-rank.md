# The exact cost of recovering fixed residue coordinates

For fixed primes B and a list of residue tuples, call a forward pair good
when every coordinate of the second tuple is equal to its value in the
first, or greater by one modulo its prime. Write C=∏_(p∈B)(p−1). Every
ordered sequence of C+1 tuples contains a good pair, and C is sharp.

W9061635 supplied the tensor rank argument. W47 gave the explicit
factorization through C rational coordinates and the short-gap pigeonhole
argument. In one coordinate the matrix entry is
1_{y=x}−1_{y=x+1}. Its row sum is zero, so its p entries are reconstructed
from p−1 entries by subtracting their sum at the omitted coordinate. The
product of the local entries factors through the tuples of p−1 choices.
If all forward pairs were bad, the restricted matrix would be lower
triangular with diagonal one. Its rank would exceed the number of features.

For sharpness take every tuple with each coordinate at most p−2 and order
them by decreasing sum of their integer representatives. A nontrivial
forward success would increase that sum, since a retained coordinate
cannot wrap. The resulting C-element unit triangular minor also shows
the exact rank over every field. The same argument works for arbitrary
integer moduli at least two with an independent coordinate in each.

Given k+1 CRT representatives in [0,H], with k≥C, put q=floor(k/C).
Partition into q buckets of width floor(H/q)+1. One bucket contains more
than C of the representatives. Read those representatives in their original
chain order. There is a forward good pair with both natural differences
at most floor(H/q), hence q times its unsigned gap is at most H.
The Lean theorem takes the actual natural representatives, and yields both
bounded differences and the simultaneous ordinary modular equivalences.

Applied to a CRT chain for k other prime factors, a witness recovers all of
B with the correct sign. Thus the necessary bound for a first record of
n=k+|B| factors is q·m+1≤D, where D is the product of the k chain primes.
If all primes in B also divide the original successive pair, the full
selected support has product at least B_product (q·m+1). For n=24 the
coefficient in this last bound rises from 46 for {2} to 66 for {2,3}.
For n=100 it rises from 198 for {2} to 420 for {2,3,5,7}. An application
with prescribed B does not require that every B-prime divide the original
pair when one only uses the bound involving D. Numerical examples with
q=0 are inapplicable.

The independent audit exhausts every subset for nine products up to 21,
computes fourteen kernel ranks modulo 65521 up to modulus 210, and verifies
the actual integer unit triangular minors. Its largest subset enumeration
covers all 2,097,152 subsets for modulus 21. Native verification of the
general Lean sources is tracked separately.
