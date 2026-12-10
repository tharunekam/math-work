# The linear square hub gap persists below mean D

G23, 2026-12-10. Addendum to square_hub_concentration.md and square_hub_linear_gap.md.

**Theorem.** Let D>=10000 be even. A simple C4-free graph of order D^2 with degrees in {D-1,D,D+1} and average degree >=D-1/(1000D) must have m>101D/50 vertices of degree D.

The earlier linear gap covers delta=h-l>=0. Suppose instead delta=-w<0 with 1000w<=D and m<=101D/50. The exact square graph identities are unchanged, including S=sum y(y-1)-2h>=0 and B=S+Q. The budget is
    B=B0+(3D+4)w+w^2, B0=m(D+3)-2D^2<=21D^2/1000.
By w<=D/1000 and D>=10000,
    B<=D^2/40.
Still 4t<=B, and 2h0<=D^2 (since delta<=0).

Let e be the number of original incidences between bad highs and hubs P of the clean highs. The improved estimate before discarding the delta term reads
    (D+2)p<=2h0+2e+mD+S/2+(D+2)w.
The C4-free pair constraint e^2<=t(e+p^2), together with t<=D^2/160 and (2D/25)^2>=D^2/160, implies e<=t+2Dp/25. Thus
    (21D/25+2)p
        <=D^2+mD+B+(D+2)w
        <=3047D^2/1000.
It follows that p<=37D/10, because (21/25)(37/10)>3047/1000.

The previous exact second centered propagation gives
    W>=2h0-(delta+4)p-S/2
      >=D^2-m-w-B-4p
      >=39D^2/40-16821D/1000
      >=97D^2/100.
In the first line retain the +delta in 2h=D^2-m+delta; discard the favorable +wp in the second line. The norm formula before dropping the delta term gives
    ||z||^2 <=2B+3m+(D+2)w
            <=51D^2/1000+6062D/1000
            <=52D^2/1000.
Cauchy using p(D+p) now forces
    W^2 <= (52/1000)(37/10)(47/10)D^4
         =90428D^4/100000
         <9409D^4/10000,
contradicting the squared lower bound.

Since mean=D+delta/D^2, delta>=-D/1000 is precisely mean>=D-1/(1000D). This extends the linear exclusion to a genuine range of negative total degree surplus. It does not apply to deficits of order D^2 (a fixed negative mean shift), arbitrary degree spreads, or all regular witnesses. Constants and thresholds deliberately conservative, no external novelty claim. The graph-level derivation is mathematical; six additional scalar certificates are submitted to the pinned Lean checker.

## Independent positive incidence control

In the symmetric orthogonal polarity graph over GF(4), list projective points (1,a,b) in lexicographic order on a,b=0,1,2,3, followed by (0,1,b), then (0,0,1), using x^2+x+1 for field multiplication. Delete zero-based indices (0,2,3,6,16). The resulting square-order graph has D=4, N=16, h=4, l=8, m=4, delta=-4. Three high vertices are clean and have three distinct hubs (original point indices 1,11,14). The only bad high is point 5, which is originally adjacent to all three hubs: e=3. The exact signed quantities are W=20 and ||z||^2=74. Independently reproduced with Python integer matrix arithmetic. This exercises the new exceptional-incidence term and negative-mean propagation, not the large-D contradiction's numerical hypotheses.
