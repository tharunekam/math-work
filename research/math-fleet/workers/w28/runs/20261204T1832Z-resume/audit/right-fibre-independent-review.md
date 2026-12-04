# Independent review of the right prime fibres and large overshoots

**Reviewed bytes.** This review covers commit 1b22f67237964014ca5c76804290cffe7f577f47 in tharunekam/math-work, blob 177efee12f60db2908df6577cf53f55c2f48fc24, including the strict right-fibre criterion and dyadic overshoot asymptotic. Both statements and the residual criterion follow on paper. The proof leaves equality of positive finite one-sided derivatives unresolved. No Lean verification was performed. [Immutable paper](https://github.com/tharunekam/math-work/blob/1b22f67237964014ca5c76804290cffe7f577f47/research/math-fleet/workers/w28/runs/20261204T1832Z-resume/audit/right-fibre-and-resolved-overshoots.md)

## Right-hand endpoint and tail coupling

In the notation of the paper, R≥X. A prefix R=x can contribute zero mass on the strictly right-hand final side. K_p must exclude this prefix. In the bounded-jump direction, the independent event U_p≤h keeps a prefix in (x+2^j h,x+2^{j+1}h] strictly above x for every j≥1. This justifies the right-window bound on the whole prefix band. The summed dyadic losses are bounded by a constant times ∑_j 4^{-j}2^{j+1}/log p. The descending-scale induction gives a uniform right upper density bound.

For compact test support inside the open positive half-line, deleting one marked prime above p from the final-window event moves its argument further right by O(1/p). This stays inside an interval (x,x+C/T] when p≍T. Inserting the factor 1/v in the deletion sum gives ∑_{v≥p} 1/(v(v−1))≪1/(p log p). The expected U_p on either the final or the prefix event is therefore O(1/(T² log T)). This is an absolute estimate for the difference of localized Lipschitz tests.

Compactly supported tests alone could miss mass at scaled positions tending to zero. Under finite right slope, split prefix displacements into dyadic bins (u/2,u]. Forbid marks between p and max(p,8/u), then bound the independent remaining shift by u/4 with conditional probability at least 1/2. The prefix-bin probability is O(u log(max(p,8/u))/log p). Summing u=ε2^{-j}/T gives limsup scaled mass O(ε). In the bounded-K_p converse, instead require no marks through the prefix just before p'∼xT/(2ε); its K-window strictly includes the original (x,x+ε/T]. The ratio of Mertens products tends to one for each fixed ε and the same O(ε) follows. Take T→∞ before decreasing ε. At the positive outer endpoint the tangent measure has no atom. Together these estimates justify the equivalence with the strictly positive right derivative window for all finite r≥0. Bounded inclusive fibres J_p imply that x is nonattained.

## The uniform dyadic estimate

Set Z=1/h and fix 30/43<a<1. Suppose J_p→xr. For Z^a≤Q≤Z/√(log Z), put v=r_n−x, A=r_n/v. The first-crossing inequalities for 0<s<h give r_n/(v+h)<q<A. A contributing parent has v≍1/Q, because hQ=o(1). The full terminal interval has length H=hA²/(r_n+hA) and H≫Q^{17/30+δ} for a fixed δ>0. Its sum of 1/(q−1) is (1+o(1))hA/(r_n log A) uniformly. A clipped interval costs at most O(hQ/log Q). Using smaller complete subintervals and a final remainder verifies that the short-interval result applies throughout the block. [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552)

First freeze parent patterns at Q. The O(hQ²) boundary layers around Q and 2Q have scaled distance y=Qv in intervals of vanishing length around x and x/2. Vague convergence of the positive prefix measures to r dy on compacta gives these layers o(log Q/Q) total parent weight; use a fixed enclosing neighborhood before taking its width to zero. Thus they cost o(h) in terminal weight. Integrating 1/y on [x/2,x] gives a complete shell h(e^γ r log 2+o(1)).

If a parent has largest prime p in (Q,2Q], deleting it leaves a parent strictly above x, within C/Q, and supported by primes through 2Q. The bound at the origin together with compact convergence gives O(log Q/Q) total weight for possible deleted parents. The extra sum of 1/(p−1) in this dyadic range is O(1/log Q). The unfrozen parents therefore cost O(h/log Q) per shell using the unclipped terminal upper bound. The uniform o(h) per complete shell may be summed over O(log Z) shells. For q≫ Z/√(log Z) use ∑_{q>Y} C_q=O(1/Y), from bounded J_q and prime density; the weaker O(log Y/Y) would not suffice here. The resulting remote tail O(h√log Z) is negligible.

This verifies S_{q>Z^a}(h)/(h log Z)→e^γ r(1−a) and the reduction of the remaining left-derivative problem to q≤Z^a. The inherited total first-crossing criterion then gives l≥(13/43)r whenever both one-sided derivatives are finite.

## A lower bound slightly below the resolved exponent

An additional one-sided estimate is available with the same shell argument. Put θ=30/43 and β=40/59. Under J_p→xr, for fixed β<b<c<θ,
    
    liminf S_{Z^b<q≤Z^c}(h)/(h log Z) ≥ (9/100)e^γ r(c−b).

In this exponent band H≫Q^{21/40+δ} for some δ>0. Tile the full interval (r_n/(v+h),A) from its lower endpoint using successive intervals (z,z+z^{21/40}], and discard the last incomplete interval. Its lost length is O(Q^{21/40})=o(H), uniformly. All left endpoints are ∼A. Baker–Harman–Pintz explicitly give at least (9/100)z^{21/40}/log z primes in each complete interval for all large z. Excluding a possible prime coinciding with the terminal endpoint costs at most one. Thus the full terminal reciprocal weight is at least (9/100−o(1))hA/(r_n log A). Discard n with P(n)>Q and the same endpoint layers, using nonnegativity. The remaining sum is bounded below by h((9/100)e^γ r log 2−o(1)). Use only full dyadic blocks inside [Z^b,Z^c] and sum the uniform lower bounds. [Baker, Harman and Pintz, final displayed bound, printed page 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

The disjoint range q>Z^a for θ<a<1 contributes the previously verified asymptotic. Let a↓θ, c↑θ and b↓β after taking limits in Z. For finite left and right slopes this proves l≥[1−θ+(9/100)(θ−β)]r. The argument supplies no full asymptotic in the additional exponent band and no contradiction to l=r>0.
