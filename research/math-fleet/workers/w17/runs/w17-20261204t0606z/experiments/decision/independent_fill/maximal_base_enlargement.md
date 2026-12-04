# Enlarging a successful independent base

Let A and B be disjoint independent sets in a finite weighted graph. Write a=w(A), b=w(B), r=1/2−a, and E=sum_{u in A,v in B,uv edge}w_u w_v. Assume all independent sets have mass less than2/5, a+b>=1/2, and the proportional half consisting of all A and (r/b) of B has ordered energy2rE/b<=1/25.

If a>=9/25, then A may be enlarged to a globally inclusion-maximal independent set while retaining a successful independent-pair half. The new filler is still independent, although it may lose vertices to the base.

Proof. Since a<2/5, r>1/10. At any extension step choose a vertex v outside A with no neighbors in A. Its mass x is nonnegative and the independent-mass bound gives a+x<2/5, so x<r. There are two cases.

If v lies in B, move it from B to A. It has no edges to the old A, and independence of B says it has no edges to the new B. Thus E does not change. New masses are a+x and b−x, and (r−x)/(b−x)<=r/b because b>=r. The cost cannot increase.

If v lies outside B, keep B and adjoin v to A. Its new cross-edge contribution is at most xb, so its cost is at most2(r−x)(E/b+x). Since r²<=(7/50)²=49/2500<1/50, and E/b<=1/(50r), this is bounded by
2(r−x)(1/(50r)+x)
=1/25+2x(r−1/(50r))−2x²
<=1/25.
The filler capacity remains sufficient because r decreases.

The base mass only grows, so the premise a>=9/25 persists. Finite iteration stops at a maximal independent set. In the Vega graph there are30 inclusion-maximal independent sets, compared with442 nonempty independent sets. This reduction applies to successful witnesses whose larger full shore has mass at least9/25; it does NOT justify selecting a maximum-weight independent set. The exact counterexamples below refute that stronger restriction.

A maximum-weight-base restriction fails at:
w=[119,10,10,0,28,28,48,0,140,160,185,141,53,53,25,0]/1000.
The unique maximum-weight independent base is2416={4,5,6,8,11}, of mass77/200. Among all feasible independent fillers its smallest ordered energy is128869/2975000>1/25, attained by25088={9,13,14}. This point is handled by the earlier anticomplete-Mantel criterion, so it does not obstruct restricting maximum-weight bases only after that exclusion. It has core.243, outer shore masses.378<=.379, maximum vertex.185, maximum independent-base product483/12500<1/25, and least13e+6τ=2.608 among the158 induced pentagons.
