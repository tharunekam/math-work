# A global lower bound for the Sadowski rank-five height

Let E be the integral equation y²=x(x−p)(x−q) with p=466830 and q=480260. For every nontorsion rational point Q, its Néron–Tate height, normalized as one half the limiting logarithmic x-height, satisfies

    24 ĥ(Q) ≥ log(64 q (q−p)²/81).

In particular ĥ(Q)>1.32. The assertions concern every rational point, so they apply to saturation of any known full-rank subgroup.

For reduced x=n/d with d>0, duplication has the homogeneous numerator F=(n²−pq d²)² and denominator G=4nd(n−pd)(n−qd). The only possible prime factors of gcd(F,G) divide 2pq(q−p). All nontorsion doubles lie on the identity component x>q. Thus F≥n⁴(1−p/q)² there.

The roots have gaps p=2·3³·5·7·13·19, q=2²·5·11·37·59 and q−p=2·5·17·79. At each bad prime ℓ≥7 exactly one gap has valuation one. Translate a colliding root to zero, and write the other roots as u,v with vℓ(u)=1 and vℓ(v)=0. Translation replaces the output numerator by F minus an integral multiple of G and preserves the gcd. If the input numerator is a unit, the translated duplication numerator is a unit, including when d is divisible by ℓ. If the numerator is divisible by ℓ, the denominator d is a unit. The translated F then has valuation two and the translated G has valuation at least two. Its reduced doubled numerator is consequently a unit. This proves that at every nontorsion double and all subsequent doubles every such ℓ is absent from the duplication gcd.

For a short first estimate, v₂(pq)=v₃(pq)=3. When ℓ=2 or 3 divides n, the valuation of n² is even and cannot equal three, giving vℓ(F)≤6. When ℓ does not divide n, F is a unit. At 5, pq/25≡2 mod5, a quadratic nonresidue, giving v₅(F)≤4. Hence at every nontorsion double the gcd is at most 2⁶3⁶5⁴. Applying this bound to 2Q and telescoping the duplication formula proves

    24 ĥ(Q) ≥ log(q(q−p)²/(6⁶5⁴)) > 14.4.

A sharper estimate follows from the three remaining local transitions.

- At 2 with d odd, if t=v₂(n) is respectively 0,1,2, or at least 3, the numerator valuations are 0,4,6,6. The denominator valuations are at least 2,6,8,8. With even d the numerator is a unit and the denominator has valuation at least two. Thus every double has denominator divisible by four, and at every subsequent duplication its numerator F is a 2-adic unit.
- At 3, when d is a unit and t=1 or 2, the valuations (v₃(F),v₃(G)) are respectively (4,2) or (6,4). Both double to t=2. When t≥3, the valuations are 6 and at least 6, so the reduced doubled numerator is a unit. Unit numerators remain units. The remaining gcd contribution on every double is therefore at most 3⁴.
- At 5, a singular input has 5|n and d a unit. Then v₅(F)=4. If v₅(n)≥2, v₅(G)≥4 directly. When v₅(n)=1, at least one of n−pd and n−qd must be divisible by 25, since otherwise y² would have odd 5-adic valuation three. Again v₅(G)≥4. Thus each double has a unit reduced numerator. A nonsingular input also doubles to a unit numerator.

Put R=2Q and write h(x)=log max(|n|,d). For each point R,2R,… the real and local estimates give h(x(2R))≥4h(x(R))+2log(1−p/q)−4log3. The initial h(x(R)) exceeds log(4q) because its denominator is divisible by four. Dividing by 4 iteratively, passing to the limit, and using ĥ(2Q)=4ĥ(Q) gives the claimed bound. Both numerical comparisons use e<2.72 and the integer comparisons implemented in the verifier.
