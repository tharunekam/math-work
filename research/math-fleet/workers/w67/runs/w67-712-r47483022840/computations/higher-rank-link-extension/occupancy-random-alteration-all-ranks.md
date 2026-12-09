# All-rank weighted occupancy alteration and explicit simplex bound

## General deterministic construction by conditional expectation

Let 2<r<k and q>=1. For each weak composition a of r into q labelled fibres let w(a)=r!/prod a_i!. For each composition b of k into q fibres write D(b)={a: sum a_i=r, 0<=a_i<=b_i}, N(b)=|D(b)| and m(b)=min_{a in D(b)}w(a). Independently select each rank composition with probability p, 0<=p<=1. For each parent b not containing a selected composition, add a fixed cheapest element of D(b). The resulting missing set M meets every parent, so its fibre hypergraph is K_k^r-free at every finite fibre size. For equal fibre sizes tending to infinity the missing density is sum_{a in M}w(a)/q^r.

The initial expected word mass is p*q^r by the multinomial theorem. The event that b is initially uncovered has probability (1-p)^N(b). Duplicate repair selections only reduce total cost, hence the expected missing density is at most
B(q,k,r,p)=p+q^(-r)*sum_b m(b)*(1-p)^N(b).
Thus d(k,r)>=1-min(1,B). This is a finite formula for all ranks, with no search for a global extremizer. For rational p it is also a deterministic construction: expose the independent decisions in fixed lexicographic order, each time retaining a choice that does not increase the conditional expectation of initial word mass plus the sum of all initially-uncovered-parent repair costs. The conditional expectation is computable as a finite rational sum (a parent term vanishes if any child is fixed selected, otherwise it is m(b)*(1-p)^(number of unfixed children)). After the choices add the cheapest child of each uncovered parent. The actual cost is no greater than the initial estimator. Endpoints p=0,1 can be handled directly. This is an existence and explicit finite algorithm proof, not an executed enumeration of the very large constructed missing sets.

## Simplex specialization

Take q=r, k=r+1. Let s(b) count positive coordinates and h(b) be their minimum. Distinct deletion coordinates give distinct children, so N(b)=s(b). The child b-e_i has weight w(b)*b_i/(r+1). Hence
B_r(p)=p+ [sum_b w(b) h(b)(1-p)^s(b)]/[(r+1)r^r].
Equivalently for r+1 independent uniform draws on r labels, B_r(p)=p+r/(r+1)*E[h(1-p)^s].

Exact evaluation without enumerating all labelled parents: for j>=1 define T_j(0,0)=1, T_j(0,n)=0 for n>0, and
T_j(s,n)=sum_{i=j}^n choose(n,i) T_j(s-1,n-i).
This counts words on s fixed labels with each occupancy at least j, by the positions of the last label. For each s the integer H_s=choose(r,s)*sum_{j>=1} T_j(s,r+1) equals sum_{b:s(b)=s} w(b)h(b), by the tail sum for positive integer h. The finite bound is p+sum_s H_s(1-p)^s/[(r+1)r^r]. The replay checks the recurrence against independent direct labelled enumeration for r=3..8, then minimizes the rational expression over p=t/1000 for the listed larger ranks. The reported lower densities are rounded down at nine decimal places using exact rational arithmetic, not floating-point rounding.

| r | t | rigorous d(r+1,r) lower (denominator 10^9) |
|---:|---:|---:|
|14|229|685665987|
|16|213|710178628|
|20|188|748186060|
|24|169|776503751|
|32|141|816227109|
|40|122|843002433|
|50|105|866464073|
|64|89|888861861|
|100|64|921091225|
|128|53|935030191|

## Closed asymptotic all-rank estimate

For r>=4 let m=floor(r/3). If S<=m then all r+1 draws lie in some m-subset; its probability is at most choose(r,m)(m/r)^(r+1) <= (2/3)^r/3. If S>m then S>r/3 and h<=floor((r+1)/S)<=3 (for r>=4). Consequently B_r(p)<=p+3(1-p)^(r/3)+r(2/3)^r/3. Taking p=min(1,6 log(r)/r), and treating p=1 by the trivial bound, gives
d(r+1,r)>=1-min(1,6 log(r)/r+3/r^2+r(2/3)^r/3).
The exact rational finite sum above is generally sharper. In particular this construction alone shows the missing density is O(log r/r) as rank grows. No literature-priority claim (asymptotic simplex constructions are well studied).

For arbitrary k>r, let l=floor((k-1)/r)>=1. Join l copies of the simplex construction with equal masses, allowing every cross-block edge. Any k vertices have at least r+1 in some block, so the join is K_k^r-free. Missing density at most min(1,B_r(p))/l^(r-1); this is a uniform all-k, all-rank lower family, in particular coefficient r^(r-1)min(1,B_r(p)) when r divides k-1. Existing stronger finite certificates remain valid. This milestone is mathematical only; no claim of global optimality, exact root, literature priority or Lean verification.
