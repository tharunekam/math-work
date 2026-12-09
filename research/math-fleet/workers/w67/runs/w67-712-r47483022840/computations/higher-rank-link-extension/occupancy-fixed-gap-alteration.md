# Fixed-gap occupancy alteration: all k>r>2 and asymptotic rate

This extends the all-rank weighted occupancy alteration in occupancy-random-alteration-all-ranks.md to explicit grouped estimates for every deletion gap g=k-r>=1. Set q=k-1. For a parent b of k draws, let s count occupied coordinates and u count singleton coordinates. Its weight is w_k(b)=k!/prod b_i!. Write (k)_g=k!/r!. Each rank child obtained by deleting d_i<=b_i, sum d_i=g, has weight w_k(b)*prod (b_i)_{d_i}/(k)_g.

There are at least N(s,u)=max(1, C(s,g)+(s-u) C(s-1,g-2)) distinct children, with the second term omitted when g=1 and out-of-range binomials zero. Indeed delete one from each of g different occupied coordinates; or delete two from a coordinate of multiplicity at least two and one from each of g-2 other occupied coordinates. These families are disjoint and injectively labelled by their deletion vector.

A cheapest child has weight at most w_k(b)*R(s,u)/(k)_g where R=(k)_g if s<g; R=1 if u>=g; otherwise R=min((k)_g, floor((k-u)/(s-g+1))^(g-u)). For the last case delete all u singletons and one from each of the g-u smallest other occupied coordinates. The largest of these selected multiplicities is at most floor((k-u)/(s-g+1)), since at least s-g+1 nonsingleton coordinates have at least that multiplicity. Every deletion product is at most (k)_g, for example by interpreting it as a count of ordered deletion draws from prescribed fibres among all ordered distinct g-tuples.

Let T_2(v,n) count words on v prescribed labels, each occurring >=2 times. T_2(0,0)=1, other T_2(0,n)=0, and T_2(v,n)=sum_{i>=2} C(n,i)T_2(v-1,n-i). The total parent word mass with (s,u) is W(s,u)=C(q,s) C(s,u) (k)_u T_2(s-u,k-u). Hence by the earlier independent-selection-and-cheapest-repair argument, for any 0<=p<=1,
 
1-d(k,r) <= p + [sum_{s,u} W(s,u) R(s,u) (1-p)^N(s,u)] / [(k)_g q^r].

This is an explicit finite estimator, with no enumeration of the exponentially many labelled parent patterns necessary. Conditional expectation in the earlier proof still yields a deterministic construction. All terms are nonnegative and the expression is convex in p; rational p yields a rational certificate. For fixed gap g this gives a stronger asymptotic than the earlier simplex-only O(log r/r) estimate:

limsup_{r->infty} r^g (1-d(r+g,r))/log r <= g*g!/(1-e^(-1))^g.

Proof: fix g and eta>0 smaller than alpha=1-e^(-1). For k=r+g uniform independent draws on q=k-1 labels, S,U have expectations q[1-(1-1/q)^k] and k(1-1/q)^(k-1), asymptotic to alpha*r and r/e respectively. Changing one draw changes S by at most one and U by at most two. The bounded differences inequality implies P(S<(alpha-eta)r or U<g) <= exp(-c r)+exp(-c' r) for positive constants depending on g,eta and all sufficiently large r. On the good event, R=1 and N>=C(floor((alpha-eta)r),g)=L. On the bad event R<=(k)_g and (1-p)^N<=1. Since sum W=q^k, the repair term is at most q^g/(k)_g*(1-p)^L + q^g P(bad). Set p=g log(r)/L for sufficiently large r so p<=1. Then repair is O(r^-g) because (1-p)^L<=exp(-p L)=r^-g and q^g/(k)_g->1. Thus limsup is at most g*g!/(alpha-eta)^g, and eta down to zero gives the displayed claim. In particular g=1 improves the previous analytic leading constant 6 to 1/(1-e^-1). For any fixed g and general k>=r+g, additive-capacity joining of floor((k-1)/(r+g-1)) equal blocks divides the deficit of the base construction by that number to the power r-1.

## Executed certificates

The replay independently enumerates all parents and their deletion children for r=3..5, g=1..3, checking N and R and every grouped word mass. It then approximately minimizes the estimator on the millionth grid for the following pairs, followed by exact upward-rounded BigInt binary exponentiation at scale 10^30, and downward rounding of final density to nine decimals. No global optimum, Lean verdict, explicit large cover enumeration or literature priority is claimed. These are certified lower bounds, not exact densities.

|r|g|p numerator / 1e6|lower / 1e9|
|---:|---:|---:|---:|
|14|2|79519|897545555|
|14|3|33417|956386724|
|14|4|26422|961549585|
|20|2|48958|939117193|
|20|3|14603|982174870|
|20|4|5684|992765023|
|32|2|24481|970600243|
|32|3|4860|994315102|
|32|4|1181|998623654|
|50|2|12065|985877874|
|50|3|1593|998185688|
|50|4|259|999707280|
|64|2|8032|990707041|
|64|3|840|999055201|
|64|4|108|999879233|
|100|2|3772|995711935|
|100|3|256|999716988|
|100|4|21|999976511|
|128|2|2461|997224588|
|128|3|131|999856224|
|128|4|9|999990581|
