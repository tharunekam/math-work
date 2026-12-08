# Rootwise selective early and late edits, with periodic and tiled rank-four gains

W67 generation 7, independent lower strand. Mathematical proof, not a Lean verdict or exact root value.

Let m=r-1>=3 and q=k-1>m. Choose arbitrary root sets L subset J. At j in J insert the missing pattern (m,1) at each offset 1,...,m-2 and delete the present pattern (m,1) at offset m. At j in L also insert (m,1) at offset m-1 and delete (m-1,2) at offset m-1. The latter was present: the m-1 prefix from j is deficient; the other possible start has only two vertices and its next colour is empty (q>=m+1). If m=3 the late deletion is symmetric, so two roots can specify the same deletion when q=4; count it only once physically, or charge twice for a valid lower bound. No deletion is an insertion.

## Proof for arbitrary simultaneous selection

Take any k-set, choose a positive cyclic cut j (last minimum of cumulative counts minus one), and take the first m+1 vertices in cyclic order. This greedy subset is old missing. If it was inserted, its heavy root is necessarily j in J, with m-set S at j and singleton x at d<=m-1. If an extra vertex y in the first m colours is at j, use the monochromatic S+y. Otherwise replace one vertex of S by y. The resulting subset has m-1 at j and at most two elsewhere, hence no heavy root of m. Its first m-2 prefixes are sufficient from j alone, and its full m-prefix is full. Its prefix of length m-1 is sufficient if either singleton lies before offset m-1. In that case it survives as old missing; otherwise both singletons lie at offset m-1 and j belongs to L, making it a specified late deletion. If there is no extra vertex in the first m colours, positivity of the (m+1)-prefix supplies a vertex at offset m, giving the specified early deletion. This is a surviving obstruction in all cases, even with zero fibre sizes and overlapping deletion specifications.

## Rootwise gain formula

Normalize nonnegative masses x to total q, and denote the old missing ordered-word polynomial by P(x). Write
 A_j=x_j^m*(sum_{d=1}^{m-2} x_(j+d)-x_(j+m)),
 B_j=x_j^m*x_(j+m-1)-(m/2)*x_j^(m-1)*x_(j+m-1)^2.
The limiting density is at least
  1-P(x)/q^(m+1)+(m+1)/q^(m+1)*sum_j max(0,A_j+max(0,B_j)).
Indeed choose J at positive combined gain and L at its positive bonus roots. The multinomial coefficients are m+1 and m(m+1)/2 respectively. The only possible overcharge is the symmetric m=3,q=4 late deletion; therefore the formula remains a lower bound there and is equality for the specified model in the absence of duplicate deletions. This dominates the previous mandatory early-edit family pointwise, including profiles where paying for all roots was wasteful.

## Explicit all-rank periodic bound

For any common divisor h>=3 of m and q, choose h-periodic masses (a,h-a,0,...,0) with a=min(h,m^2/(2(m+1))). Select only the root a in each period, without late edits. The unedited polynomial equals q*m^m by the prior periodic window identity. Each selected root has early gain a^m*(m-2a), since its predecessor is zero and x_(j+m)=a. Thus
  d(k,r)>=1-[m^m-(m+1)/h*a^m*(m-2a)]/q^m.
The choice of a maximizes a^m*(m-2a) on [0,h] by differentiation. In particular h=m yields gain coefficient (m^2/(2(m+1)))^m, and h=m/2>=3 yields twice that coefficient. This is not a global optimization of the periodic family.

## Rank-four improvements

For every q>=5 let t=floor(q/5), choose roots 0,5,...,5(t-1) for early edits only, and at each root j set x_(j+1)=17/16, x_(j+3)=15/16; all remaining masses equal one. Each affected pair belongs to windows of length three, and no such window contains perturbations from different pairs: successive changed coordinates between blocks are separated by at least three, including across the cyclic seam. Hence the previously proved single-pair polynomial correction and selected gain add exactly. This proves
  d(k,4)>=1-27/q^3+7361*t/(32768*q^4).
It strictly improves the single-pair bound for every q>=10 (other available constructions can dominate).

For 4|q use period-four masses (21,20,10,13)/16, select roots 0 and 3 modulo four, and choose only root 0 for late edits. No symmetric deletion is duplicated even at q=4. Direct substitution into the rank-four polynomial
  P=sum_j [a^4+4a^3(b+c)+6a^2*b^2+12a^2*b*c]
with (a,b,c,d) the consecutive masses, gives the edited missing word polynomial q*1745897/65536. Equivalently with integer masses (21,20,10,13) it is q*1745897. Thus
  d(k,4)>=1-1745897/(65536*q^3), 4|q.
For q=4 this is 2448407/4194304, strictly better than the preceding 4861443/8388608. The earlier period-three bound can be stronger when both apply. Take the maximum of available bounds. No literature-best claim.

The replay actually executed the exact occupancy obstruction test for four masks and several ranks, and the ordered-word and periodic window identities using BigInt. It is not a kernel audit. Root remains IN_PROGRESS.
