# A power-saving mean gcd and short cofactors of near-rational Euler ratios

Fix a/b∈(0,1) in lowest terms, with no squarefree Euler ratio equal to a/b, and C>0. Let H→∞, let m be the marked squarefree integer through H attached to the ordinary prime bits of means 1/p, and write φ(m)/m=c/d in lowest terms. Let q be the largest prime factor of d and t=d/q. The empty or d=1 pattern cannot meet the window below for large H. For 1≤T≤H^(1/40),

    H P(|c/d−a/b|≤C/H, t≤T)
       ≪_{a,b,C} H^(−1/9) T^(40/9) (log log H)^(1/3)/log H.          (1)

In particular the mass is o(1/H) even at T=H^(1/40). The region includes every admissible factorization of q−1. The estimate requires no density hypothesis at a/b. Under a finite positive derivative, the full-to-prefix theorem (55e615e74b9ff8948a991a66d874e21dd58aac12) then implies that, conditional on the infinite product hitting any fixed positive-length signed window a/b+I/H, its H-prefix reduced denominator satisfies d/P⁺(d)>H^(1/40) with probability tending to one. This does not control larger cofactors.

## An elementary shifted gcd count

Let X be large, A a positive integer, y a nonzero integer with |y|≪A, and G(n)=gcd(An+y,φ(n)). In X≤n≤2X ignore the resonant integers n=u p for which A u+y=0, p prime and p does not divide u. For 1≤B≤X,

    #{remaining n : G(n)≥X/B}
       ≪ X^(2/3) B + X^(2/3) B² |y| log log X + A B² X^(1/3).        (2)

Constants may depend on the bound for |y|/A. For large X the linear form is positive. Write U=φ(n)/G(n)≤2B, V=(An+y)/G(n)≪AB.

If n has a divisor e with X^(1/3)≤e≤2X^(2/3), write n=e j. Since φ(e) divides φ(n), it divides U(Ae j+y). Solvability implies gcd(UAe,φ(e)) divides U y. Hence j lies in one residue class with modulus ≥φ(e)/(U|y|). Using e/φ(e)≪log log(3e), sum 1+O(XU|y|log log X/e²) over the e in range and over U≤2B. This gives the first two terms of (2).

In the remaining case n has a prime factor p>2X^(2/3). Indeed a prime between X^(1/3) and 2X^(2/3) would itself be suitable; if every prime is smaller than X^(1/3), multiply prime factors with repetitions until the product first exceeds or equals X^(1/3). The result is ≤X^(2/3). Thus write n=u p with u<X^(1/3) and p∤u. Once U,V,u are chosen the equation

    (Vφ(u)−UAu)p = Vφ(u)+Uy

determines p uniquely unless both sides vanish. In that case A u+y=0, exactly the deleted resonance. The O(AB²X^(1/3)) choices prove (2). No prime distribution estimate for p or q is necessary. Related congruence-counting methods and their prime-times-fixed-factor exception appear in W. Banks, A. Güloğlu and C. Nevans, On the congruence N≡a (mod φ(N)), Integers 8 (2008), A59, https://www.kurims.kyoto-u.ac.jp/EMIS/journals/INTEGERS/papers/i59/i59.pdf. Their Theorem 2 fixes its shift. Bound (2) uses the explicit uniform dependence proved here.

For A≪t, 1≤|y|≪t and t≪X^(1/3)/log log X, split the gcd sum at X/B and bound the high part by 2X per term. Choose B=(X^(1/3)/(t log log X))^(1/3), modifying by constants or rounding if necessary for B≥1. This gives

    Σ_{X≤n≤2X, nonresonant} G(n)
        ≪ X^(17/9) t^(1/3)(log log X)^(1/3).                         (3)

## Two layers and the exact resonance

Set k=bc−a d, which is a nonzero integer. With q≤H and d=tq,

    |k|≤bCtq/H≤bCt,    q≥H|k|/(bCt).

Let n=q−1, A=at and y=at+k, so An+y=bc. The largest prime dividing m survives in its reduced denominator because it cannot divide φ(m), hence q divides m. If y=0, deleting q gives φ(m/q)/(m/q)=c/[t(q−1)]=a/b, impossible. Thus 1≤|y|≪t.

Write J₀=gcd(c,φ(d)), d₁=φ(d)/J₀, c₁=c/J₀ and J₁=gcd(c₁,φ(d₁)). Since φ(d)=φ(t)(q−1) and gcd(c,q−1) divides the nonzero y,

    J₀ ≤ φ(t)|y| ≪ t²,           J₁ ≤ t G(n).

For the second inequality d₁ divides φ(t)n. Both φ(d₁) and φ(n) divide φ(φ(t)n); the ratio φ(φ(t)n)/φ(n) is an integer at most φ(t)≤t, by the Euler product. Consequently gcd(c₁,φ(d₁))≤t gcd(c,φ(n))≤t G(n).

At the ranges in (1), q≳H/t. If the excluded resonance of (2) held, then n=u p with u=−y/(at)=O_{a,b,C}(1), so p≫H/t≫t≥|y|/O_{a,b,C}(1). Thus eventually p>|y|. Since p|q−1 and gcd(c,q−1) divides y, it follows that p∤c. After deleting q the residual Euler ratio equals c/[t(q−1)]. Its reduced denominator contains p, so p divides m/q. Deleting p also yields

    φ(m/(p q))/(m/(p q)) = c/[tu(p−1)] = a/b,

as bc=at(q−1)+y=atu(p−1). This contradicts nonattainment and justifies using (3) uniformly on every actual label.

## The normalized contribution

Let g=m/d. After peeling d from the squarefree m the residual Euler ratio has numerator c₁, denominator d₁, both reduced. Peeling d₁ again gives numerator c₂=c₁/J₁ and denominator d₂=φ(d₁)/J₁. The coprime d₁,d₂ divide g and dⱼ≥cⱼ. Thus g≥c²/(J₀²J₁). The normalized weight of the label is

    wₘ=H ∏_{p≤H}(1−1/p)/φ(m) ≪ H J₀²J₁/(d³log H)
       ≪ H t² G(q−1)/(q³ log H).

Here c≍_{a,b,C}d for large H. Given t,k,q the ratio c/d is fixed and corresponds to at most one squarefree m: cancel shared support primes and compare the largest remaining prime in the two Euler products. Hence an upper bound may sum this weight over all integers n=q−1 in each dyad X≤n≤2X with the resonances removed, discarding primality. By (3) this costs

    ≪ H t^(7/3) X^(−10/9)(log log H)^(1/3)/log H

per dyad and fixed t,k. Start dyads at a constant times H|k|/t, justified by the lower bound on q, and stop at H. Their sum is geometric; the hypotheses for (3) hold uniformly since t≤H^(1/40). Summing |k|^(−10/9) over nonzero integers and t^(31/9) over t≤T proves (1).

At a true finite derivative one can transfer prefix event {t≤T} jointly with a bounded signed window at cost o(1/H) and divide by its positive asymptotic mass. The absence of a distinguished critical prime does not affect any step. The complementary portion with t>H^(1/40) still includes both critical and noncritical paths and leaves the full derivative question unresolved.