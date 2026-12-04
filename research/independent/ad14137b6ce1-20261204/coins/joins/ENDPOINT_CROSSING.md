# Finite price-gap automaton for exact signed-word counts

The disjoint crossing criterion in ../algebra/EXACT_BALANCED_DUAL.md uses
only the sign counts (P,N) of the right-optimal path at a rational price
a/d. Here b=d-a. The integer price is aP+bN and the secondary tie cost
is P-N. Let the two right-optimal endpoints for x,x+1 have integer
price gap g and secondary gap e. Initially g=a and e=1. The odd middle
may use either the first endpoint plus a positive term or the second
plus a negative term. If the first wins, the two child secondary gaps
are 1 and e-1. If the second wins they are e-1 and 1. Consequently e≤1
at every input word. At equal integer prices the second candidate has
relative slope e-1≤0, strictly below the first candidate's slope 1.
Thus the middle uses the first endpoint precisely when g+b>a, and uses
the second otherwise. No secondary gap need be stored.

Put k=min(a,g+b). The new price gaps are k and g-k, both lying in
[-b,a]. For every g in this finite interval separately track the
population of each (P,N) at endpoint U=x and endpoint V=x+1. The even
child U retains the parent's U counts. The odd child V retains its V
counts. Each of the other two endpoints receives the winner's counts
plus one term of its winning sign. Both copies are necessary. The two
endpoint populations are never multiplied or compared entrywise, since
the common price gap already decides the winner. Their separate sums
are each exactly 2^l at width l before optional pruning.

For an upward crossing at budget m, the necessary terminal counts are
(P,N)=(m+bk,m-ak) for some k≥1. Each transition above adds either one
term or zero terms. A backwards pass computes minima and maxima of P,N,
P-N and the integer price separately over all continuations ending at U.
Dropping a current entry is sound if no terminal target satisfies these
necessary bounds. They remain valid for intermediate widths, because a
word at U can be extended by zeroes without changing its optimal pair.
All test arithmetic is integral. The counts use a fixed number of
64-bit limbs and check addition overflow. Compile endpoint_crossing.cpp
with -O3, -std=c++17 and -DCROSSING_LIMBS=5 for widths through 319.

This implementation accelerates the same disjoint price sum. For example,
price 28/57 at widths 213..268 and budgets 55..62 has exactly the same
events in the joint lexicographic and finite-gap counters. It is a
finite arithmetic result about unrestricted signed words.
