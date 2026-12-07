# Exact cancellation at the first denominator

Fix a reduced rational a/b in (0,1) unattained by any squarefree Euler ratio. In the independent prime prefix through H, take m to be the product of selected primes (selection probability 1/p), c/d=φ(m)/m in lowest terms, q the largest prime of d, and t=d/q. For each fixed C>0, ε>0 and 1≤T≤H^(1/5),

    H Pr(|c/d−a/b|≤C/H, t≤T) ≪_{a,b,C,ε} H^(−1/3+ε) T^(5/3).

Thus the normalized contribution vanishes with a power saving at every T=H^θ for θ<1/5. The equality case θ=1/5 and the full derivative question remain open.

## Exact peeling

Use the squarefree denominator peeling and label uniqueness from rational-window-unbalanced-denominator.md. Write n=q−1, k=bc−atq and A=at, y=A+k, so An+y=bc. Nonattainment gives k≠0 and y≠0. The window gives |k|,|y|≪t and q≫H|k|/t. Since gcd(c,t)=1, gcd(t,k)=gcd(t,b). Consequently gcd(A,y)=gcd(at,k)≤ab.

Unlike the earlier estimate, take the *actual* h=gcd(c,n). Then h|y. Set

    v=n/h,  j=gcd(c/h,φ(t)),  D=φ(t)/j.

Since gcd(c/h,v)=1 and φ(d)=φ(t)n, the first numerator gcd is J₀=gcd(c,φ(d))=hj. The next reduced fraction has numerator c₁=c/(hj) and denominator d₁=Dv. In J₁=gcd(c₁,φ(d₁)), the quotient φ(Dv)/φ(v) is an integer ≤D, by prime factorization. As Av+y/h=bc/h=bjc₁, we obtain

    J₁ ≤ D G(v),   G(v)=gcd(Av+y/h,φ(v)),
    J₀²J₁ ≤ h² jφ(t) G(v) ≤ h² t² G(v).

The two-layer normalized weight is ≪H J₀² J₁/(d³ log H) for c/d in the given window. Hence each label costs at most O(H h² G(v)/(t q³ log H)). Both the t in the denominator and the variable v=n/h matter here.

## Uniform shifted totient estimate

For fixed t,k, take X≤q−1≤2X and W=X/h. On every required h| |y| we have W≫H/T²≫H^(3/5). The variable v runs through [W,2W]. The progression-one estimate from rational-window-progression-gcd.md applies with linear coefficient A and shift Y=y/h. For clarity, when G(v)≥W/B put U=φ(v)/G(v)≤2B. A divisor e of v in [W^(1/3),2W^(2/3)] imposes φ(e)|U(Ae(v/e)+Y). With g=gcd(U,φ(e)), the number of v/e is at most 1+O(W g gcd(e,Y)log log(3W)/e²), since gcd(A,Y)≤ab. Summing over e and U≤2B costs O_ε(B W^(2/3+ε)) by the divisor-sum estimates in that paper. Here all parameters and nonzero shifts have polynomial size in W.

Without a middle divisor there is p|v prime, p>2W^(2/3), by multiplying small prime factors until they cross W^(1/3). Write v=u p; then u≤W^(1/3) and p−1|U(Au+Y), since p−1|φ(v). For prescribed U,u this leaves W^ε possible p unless Au+Y=0. The exceptional possibility gives Ahu+y=0 and n=(hu)p, precisely the earlier excluded resonance. To see it directly, hu=O(1) and p≫X≫t, whence p∤c because p|n and gcd(c,n)|y. The residual denominator after deleting q therefore contains p, so p divides m/q. Deleting both p and q gives the attained ratio c/[thu(p−1)]=a/b, using bc=Ahu(p−1). This contradicts the hypothesis. Summing G(v) over dyadic bins now gives O_ε(W^(5/3+ε)) on nonresonant values.

## Summation

The exact h identifies disjoint pieces of the actual labels. We may enlarge each piece to all nonresonant v and sum once for each positive h| |y|, by injectivity of the squarefree Euler ratio. Thus the dyad for the fixed t,k contributes at most

    O_ε(H t^(−1) X^(−4/3+ε) Σ_{h||y|}h^(1/3))
       = O_ε(H t^(−2/3+ε) X^(−4/3+ε)),

where the sum is over divisors of |y| and we dropped the logarithmic saving. Start X at a constant multiple of H|k|/t and sum dyadically. The nonzero k sum converges (take the internal ε small), and summing t^(2/3+ε) up to T proves the assertion. A finite positive derivative at a/b, using the earlier full-to-prefix transfer, would require that conditional on any fixed positive-length rescaled window, t>H^θ with probability tending to one for every θ<1/5.

An independent review checked each cancellation, the uniformity in h, the resonance and the final exponents. The companion exact integer program also checks 65,535 squarefree inputs (all nonempty subsets of the first sixteen primes) and 262,086 nondegenerate center tests. The finite replay tests the arithmetic identities only.
