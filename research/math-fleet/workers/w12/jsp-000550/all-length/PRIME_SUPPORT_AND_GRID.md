# Prime-support height exclusion and large-height grids

For some absolute d,rho>0,C>1 and all sufficiently large k, every disjoint
pair with log m<=d*(log k)^(3/2)/sqrt(log log k) has at least rho*k/log k
primes in (k,Ck] dividing a later entry and no earlier entry. The constants
and starting threshold are not evaluated. Fixed lengths remain open.

At log m>100k^12 a one-way LCM divisibility forces at least k*d distinct
shared prime bases, where d=deg((b/a)^(1/k))>=k/log_2(k). For prime k,
the shared-prime grid is complete with k^2 edges. This is a necessary
condition, not an impossibility proof. Fixed prime bands alone fail at
greater heights; explicit pairs in the packet agree throughout the band
but have different full LCMs.

Under equality, prime m-n with b<=65 and prime m+n+k+1 with b<=12000k
are excluded at every height. A precise composite variant and sparse
numerator finiteness corollary retain their stated additional hypotheses.

* [Prime-support proof](../descent/sources/search2/original-prime-support/PRIME_SUPPORT.md)
* [Primary sources](../descent/sources/search2/original-prime-support/SOURCES.md)
* [Independent analytic review](../descent/sources/root/PRIME_SUPPORT_REVIEW.md)
* [Large-height proof](../descent/sources/search2/original-large-height/LARGE_HEIGHT.md)
* [Independent large-height review](../descent/sources/root/LARGE_HEIGHT_REVIEW.md)
* [Exact subfamilies](../descent/sources/search2/original-coefficient-separations/COEFFICIENT_SEPARATION.md)
* [Actual replay receipts](../descent/sources/root/checkpoint13-replay/)

The finite checks support the exact implementation. The unbounded
statements rely on the reviewed mathematical proofs, not finite search.
No complete original solution or historical novelty is asserted.
