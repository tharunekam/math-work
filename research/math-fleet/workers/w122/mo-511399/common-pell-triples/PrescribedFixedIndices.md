# Primitive four-input models at small Pell indices

In the standard prescribed-height construction of PrescribedFixedFour.md, suppose the prescribed positive integer \(m\) is an odd nonsquare prime power with \(m\ge5\) and \(v_3(m)\ne1\). Allow both coefficient orderings \(A<E\) and \(A>E\). For any fixed nondegenerate signed index \(j\), the primitive four-input models are effectively finite even with no bound on \(m,T,g,A,E\). At \(1\le |j|\le128\), excluding \(j=-1\), there are exactly 19 parameter rows. The only \(m\)'s occurring are \(5,7,27\). All 19 already appear among the 74 verified models of PrescribedOrbitBounds.md.

There are exactly three rows through \(|j|\le40\). In order \((j,m,g,T,A,E)\) they are
\[
(-30,7,2,146,3045,62),\qquad
(-32,5,3,49,480,43),\qquad
(33,5,17,49,480,1387).
\]
In particular, 30 is the first possible absolute index in this class. This concerns the stated standard orbit and the primitive four-input construction. A third-factor square without the prescribed regular fourth mark is a different condition.

## Bounds without a coefficient cutoff

The normalized integer parameters satisfy \((A,E)=1\),
\[
 T^2=1+mA,\qquad g^2A=4m(1+mE),\qquad
 mE\mid 4mJ+g^2EJ+gK,\qquad J=j(j+1),\quad K=2j+1.
\]
The last condition is divisibility of the regular input. Indeed \(gw\equiv g^2(A+E)J+gK\bmod mE\), and the second displayed identity can be substituted modulo \(mE\). We consider \(J>0\). Let \(h=(g,m),\ g=hr,\ m=h^2s\). This representation is integral because \(h^2\mid4m(1+mE)\), \(m\) is odd and \((h,1+mE)=1\). Furthermore \((r,hs)=1,\ s\ge3\), and reduction of the last congruence modulo \(h^2\) gives \(h\mid K\).

Set \(D=4mJ+gK\). Then \(E\mid D\). The possibility \(D=0\) forces \(m=K^2\). In fact \(g=-4mJ/K\); the regular-input condition then gives \(m\mid g^2J\), so \(K^2\mid m\) by \((16J^3,K)=1\). Inserting \(g\) in \(E=g^2A/(4m^2)-1/m\) shows \(m\mid K^2\). We may therefore use \(E\le4mJ+g|K|\).

Now \((m/h)^2\mid T^2-1\), since \(r^2A=4s(1+mE)\) and \((r,s)=1\). Put \(M=m/h=hs\). As \(M\) is an odd prime power, every square root of one modulo \(M^2\) is a sign. Write \(T=tM^2+\epsilon\) with \(t\ge1,\epsilon\in\{1,-1\}\). One obtains
\[
 4mE=(rt)^2 M^2+2\epsilon r^2t-4,\qquad m\mid\epsilon r^2t-2.
\]
If the latter integer is zero then \(r=1,t=2,\epsilon=1\), giving \(E=s\) and \(s\mid A\), contrary to primitivity. Since \(M\ge5\), the two error terms in the formula for \(4mE\), relative to \((rt)^2M^2\), have combined magnitude at most \(6/25\). Consequently \(E\ge(rt)^2s/6\). With \(J=(K^2-1)/4\), \(h\le |K|\) and \(s\ge3\),
\[
 (rt)^2<6h^2K^2+2h(rt)|K|,\qquad rt<4h|K|.
\]
Thus all \(h,r,t,\epsilon\) can be enumerated, then \(m\) runs through the eligible divisors of the nonzero \(\epsilon r^2 t-2\). In particular, \(m<16h^2K^2+2\).

## Exact census

The verifier enumerates \(h\mid |K|\), the positive integers \(r,t\) in the preceding bound, both signs and all compatible odd prime powers \(m\mid|\epsilon r^2t-2|\). For \(h>1\) only the prime dividing \(h\) can occur. At the final step it uses integer arithmetic to rebuild \(T,A,E\), test the exact regular-input divisibility and primitivity, and match each surviving tuple against the verified 74-model receipt. For 255 signed indices there were 2,911,199 divisibility candidates before the final exact tests. The previously checked coefficient/mark identities establish that all 19 survivors really are four-input models. As a result, on these models an additional square input, if any, exceeds 5,000,000, and with the first two factors' product square it exceeds \(10^{5\,000\,000}\).

## General composite heights

An effective partial extension holds with no prime-power assumption. Keep \(h,r,s,M,D\) as above, and split \(M=uv\) into relatively prime sign factors with \(u\le v\), \(v^2\mid T-\epsilon\) and \(u^2\mid T+\epsilon\). This partition is available by taking each odd primary component of \(M\) in its entirety. Writing \(T=t v^2+\epsilon\) gives
\[
 4mEu^4=(rt)^2M^2+2\epsilon r^2t u^2-4u^4,\qquad
 m\mid 2u^2(\epsilon r^2t-2u^2).
\]
The latter factor cannot vanish: it would give \(E=s/r^2\), hence \(r=1,E=s\) because \((r,s)=1\); then \(s\mid A\) again. If \(rt\ge4\), use \(v\ge3\) and \(u\le v\) to bound the two relative errors by \(2/9\) and \(1/4\). The preceding upper bound on \(E\) yields
\[
 E\ge (rt)^2s/(8u^4),\qquad
 (rt)^2<8u^4h^2 K^2+\tfrac83u^4 h(rt)|K|,
 \qquad rt<5u^4 h|K|.
\]
The last inequality also holds when \(rt<4\). Therefore \(m<50u^{10}h^2K^2+4u^4\). For a fixed \(j\), an infinite sequence of different primitive nonsquare heights must have unbounded smaller sign factor. In particular, only finitely many such models can have the factor outside a single prime-power divisor uniformly bounded. The composite-height inequality alone does not classify all composite heights.

Run search-prescribed-fixed-indices.cjs alongside prescribed-orbits.json to reproduce prescribed-fixed-indices.json.
