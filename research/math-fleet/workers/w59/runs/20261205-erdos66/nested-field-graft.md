# Exact preservation across odd subfield extensions

Let K⊂F be a finite extension of odd degree and odd characteristic. Let R⊂K× contain no opposite pair, and write Pᵣ(F)={(x,x²/r): x∈F} and S=⋃ᵣ∈R Pᵣ(F). One can replace S∩K² by an arbitrary set B⊂K². For A=B∪(S∖K²), the ordered group counts satisfy

    r_A(g)=r_B(g)                    for g∈K²,
    |r_A(g)−r_S(g)|≤2                for g∈F²∖K².

For g=(u,z)∈K² and a representation of g on Pᵣ(F)×Pₛ(F), the first horizontal summand x solves (r+s)x²−2rux+ru²−rsz=0. Its leading coefficient is nonzero. A root in F has degree one or two over K, and odd extension degree rules out two. Hence x,u−x and their vertical coordinates all belong to K. A point of K² added to a point outside K² cannot give g. This proves the first formula.

In fact every nonzero coset of K² in F² contains at most one point of S. If a point (u−x,z−y) in such a coset belongs to Pₛ(F) with x,y∈K, then in the K-vector space F/K one has

    s·z̄+2x·ū=overline(u²).

When u∈K and z∉K there is no solution. When u∉K, the two classes ū and overline(u²) are independent, since a dependence would give a quadratic equation for u over K. Thus either z̄ and ū are independent and uniquely determine both s,x, or there is no solution. Then y is fixed by the parabola equation. In an exterior row both the original and replacement cross-counts with K² have value zero or two, since the two orientations are distinct; the exterior–exterior count is unchanged. This proves the second formula.

## Countably many compatible stages

Fix c>0 and start with a sufficiently large finite field K₀ of odd characteristic at least five and any A₀⊂K₀². Inductively write t=|K_{j−1}|, m=(t−1)/2. Take Kⱼ/K_{j−1} of odd degree dⱼ nearest m²/(2c log t), choosing an odd integer at least three. Use a good set R of one representative per antipodal pair in K_{j−1}× as in finite-field-flat.md. The raw union Sⱼ of these parabolas in Kⱼ² has r_{Sⱼ}(g)=m²+O(t^(3/2)) at every nonzero g, by the signed-character estimate there. Set Aⱼ=A_{j−1}∪(Sⱼ∖K_{j−1}²). No extra symmetric pairs at the origin are required: all inner rows, including zero, inherit their exact preceding counts.

Let G=⋃ⱼ Kⱼ² and A=⋃ⱼ Aⱼ. Every representation uses two elements from a finite stage. For g∈Kⱼ², the first formula proves that its count at every later finite stage remains r_{Aⱼ}(g). Consequently r_A(g)=r_{Aⱼ}(g), including in the infinite union. Define H(g)=|Kⱼ|²=t^(2dⱼ) when j is the first stage containing g. Uniformly on the outer shell Kⱼ²∖K_{j−1}² one has r_A(g)=m²+O(t^(3/2)) and c log H(g)=m²+O(c log t). Hence r_A(g)/log H(g)→c uniformly as the shell index increases. This is a theorem for a countable additive group with a shell height; cardinality of the surrounding finite field square defines that height.

## The boundary at an ordinary integer prefix

Consider any nested digit enumeration taking K² to the first N=|K|² nonnegative integers and every other coset of K² in F² to one consecutive block of length N. Each outer block then has at most one selected point. At the ordinary integer n=2N the inner–inner count is zero. An inner–outer summand from the outer part must belong to [N+1,2N], which meets at most two outer blocks. This gives at most four ordered inner–outer representations. The only possible outer–outer pair is (N,N). Thus the ordinary row at 2N has at most five ordered representations for every ordering of these blocks and every inner set. Further stages whose points lie beyond |F|² preserve that bound. This explicit sequence of boundary rows prevents the field tower from yielding the integer limit by this digit enumeration.
