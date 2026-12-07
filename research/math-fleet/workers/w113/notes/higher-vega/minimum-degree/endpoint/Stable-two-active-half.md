# A quantitative sparse half with two strong active pairs

Use the quantitative nine-class setting and notation in [the interval slack theorem](Measured-active-interval-stability.md): equal opposite outer masses \(t_i\), internal masses \(U_i=t_i+h\), \(h=1/3-\sum t_i\); degree floor \(1/3-e\); true saturation across different core phases and normal internal neighbors at matched outer endpoints. The designated same-outer landmark in each phase sees its whole internal phase, as in an actual tight-six frame. Suppose exactly two outer diagonals are active and every one of the five relevant active or core pair edge masses is at least \(\sigma\).

**If \(\sigma>\max(15,K)e\), the graph has a half of unordered energy at most \(1/64+29e/3\)**, where \(K=11\) is the independently replayed odd-core stability constant. For an ordinary rounded graph with \(n=3k+r\) as in the interval theorem, \(e=10r/(3n)\), and clipping back to uniform weights, this is at most \(1/64+1223r/(36n)\). In particular \(n\ge7800r\) suffices for a strict ordinary sparse floor-half. At these sizes a failure in any original maximal triangle-free rounded two-active frame implies that some relevant normal class pair has at most \((7+10\max(15,K)/3)rn\) actual edges.

## The four-block core and its split phase

The interval theorem and the strict threshold ordering give a genuine four-block core path. Write \(a,b\) for the pure phases' outer masses, \(c\) for the split phase's. For any active phase of outer mass \(\tau\), choose a matching edge and an internal neighbor of each endpoint. These vertices and the designated same-outer landmark form a five-cycle in its local triple. The three outer points require local degree \(U_i-e\); the two internal points of core degrees \(d_1,d_2\) require \(1/3-d_j-e\). Every vertex in the triple sees at most two marks. Therefore
\[
            (d_1+d_2)/2 \ge 1/3-3\tau/2+h/2-5e/2.
\]

Suppose the split phase is active, and \(b\) is the pure active phase. Let \(y\) be the split block mass adjacent to the pure \(b\)-phase, and \(z=c+h-y\) the other block. Its other pure phase is passive. The pure active core degree is \(a+h+y\), hence
\[
                   y\ge c-b+(b+h)/2-5e/2 .
\]
A point of the \(z\) block can miss at most \(c-b+e\) local outer mass. If a matching endpoint in the split phase saw only that block, its horizontal degree would be at least \(y-e\); any of its internal neighbors would miss this horizontal degree, a contradiction because \(b+h=U_b\ge3\sigma>9e\). Thus both endpoints of any split matching edge have internal neighbors in the \(y\)-block, of core degree \(b+h\). The five-cycle bound now gives \(c\ge2a+h-5e\).

The sum of the two pure core degrees is \(1-2(a+b+c)\). One is at least \(1/3-2a-e\) and the other at least \(1/3-3b/2+h/2-5e/2\). This gives \(c\le a+(b+h)/2+7e/2\) and hence \(b\ge2a+h-17e\). But each \(z\)-vertex misses a cover of the split matching diagonal, so \(c-b+e\ge\sigma\). Substituting in the same upper bound gives \(b+2\sigma\le2a+h+9e\), impossible when \(\sigma>13e\). The split phase is passive.

## Stability of the two pure pentagons

Put \(t=(a+b+c)/3,\ x=1/3-2t,\ R=(1-2(a+b+c))/2=3x/2\). At the two split endpoints the degree bound gives \(a,b\le c+e\). The sum of the two pure five-cycle inequalities gives \(3c\le a+b+c+10e\). It follows that
\[
  t-2e/3\le c\le t+10e/3,\qquad
  t-23e/3\le a,b\le t+13e/3 .
\]
For each pure active phase \(i\), of outer mass \(t_i\), let \(d_i\) be its common core degree and put \(\eta_i=d_i-(1/3-3t_i/2+h/2)+5e/2\). Both \(\eta_i\) are nonnegative. Their sum is \((a+b+c-3c)/2+5e\le6e\).

In the local five-cycle the integral of \(2-\#\{\text{adjacent cycle marks}\}\) over the local triple is at most \(2\eta_i\le12e\). Thus all but mass \(12e\) see precisely two nonconsecutive cycle marks. Their five possible pentagon types have edges only between consecutive types. Let \(\alpha,\beta\) be the masses of the good nonisolated outer types in \(A_i,B_i\), and \(\gamma,\delta\) the two good internal types. Label the cycle positions as in [the exact identification](Two-active-passive-split-sixteen.md). The two marked internal points miss, respectively, all of the corresponding nonisolated good outer type. Their local degrees give \(\alpha,\beta\le 2t_i-1/3+d_i+e\le U_i/2+9e/2\). The two marked outer endpoints can only see the appropriate good opposite outer type, its allowed good internal type, and at most \(12e\) exceptional mass. Thus \(\beta+\delta,\alpha+\gamma\ge U_i-13e\). This gives \(\gamma,\delta\ge U_i/2-35e/2\); since \(\gamma+\delta\le U_i\), both are at most \(U_i/2+35e/2\), and \(\alpha,\beta\ge U_i/2-61e/2\). We may round this last loss up to \(31e\).

Every good internal vertex misses at least one whole corresponding good nonisolated outer type. The total missing vertical incidences integrated over \(X_i\) are therefore at least
\[
                       U_i^2/2-37U_i e.
\]
Indeed good internal mass is at least \(U_i-12e\); use the positive part of \(U_i/2-31e\) for each such point. This argument only uses forbidden type adjacencies and lower degrees. It does not require maximality to fill any almost-complete local bipartite link.

## The physical half

Take the larger side of the bipartite core path. It contains an entire pure phase \(X_i\) and one passive split block, and has mass at least \(R\). The inequalities above give \(|U_i-x|\le8e\), while \(U_i\ge3\sigma>45e\); thus \(R\ge U_i\). Select all \(X_i\) and \(R-U_i\) of the passive block. Add either entire outer parity, using the cheaper one. Both choices give a half, and each of the two pure selected parts is independent. The mean energy over the two parities is at most
\[
        t_iU_i+c(R-U_i)-U_i^2/4+(37/2)U_i e .
\]
Since \(R\le1/2,\ x,U_i\le1/3,\ t_i\le t+13e/3,\ c\le t+10e/3\), its difference from \(tR-x^2/4\) is at most \((13/6+4/3+37/6)e=29e/3\). Finally \(tR-x^2/4=1/64-(36t-15/4)^2/324\le1/64\). The true floor-half statement follows by the already verified clipping and pairwise rounding of the original vertex capacities.

### When every core phase has positive macroscopic mass

The sparse-pair alternative can be localized to an outer matching. In the original rescaled graph let \(m_i=\int_{A_i\times B_i}W\), let \(q_{ij}=\int_{X_i\times X_j}W\), and assume \(\min U_i\ge\rho>0\). At any point of \(X_i\) the missing local outer mass is at least \(m_i\). Its other possible neighbors are the two core phases. After integration over \(X_i\),
\[
             m_i\le t_i-t_j+e+q_{ij}/U_i .
\]
Indeed the full allowed mass \(2t_i+U_k\) away from \(X_j\) is \(1/3+t_i-t_j\). Adding the two directions gives \(m_i+m_j\le2e+q_{ij}(1/U_i+1/U_j)\).

Consequently, whenever an original rescaled active or core edge integral is at most \(K_0e\), some **active outer** diagonal has edge integral at most \(2e(1+K_0/\rho)\). If the small pair is internal it contains at least one active phase, since two or three phases are active; otherwise use the small diagonal itself. Under the rounded uniform weighting add \(7r/n\) for the product-measure transport. For fixed positive \(\rho\) the exceptional active diagonal therefore has \(O_\rho(rn)\) original edges. This conclusion uses only the original edge integrals, before the monotone core completion.

For the small active phase \(i\), take \(C_i\) to be the vertices of horizontal degree at least \((U_i-2e)/2\). Every active edge has its two horizontal degrees summing to at least \(U_i-2e\), so \(C_i\) covers that diagonal. Its weighted mass is at most \(4m_i/(U_i-2e)\) by integrating the horizontal degrees. Hence when \(U_i\ge\rho\) and \(e\le\rho/4\), some active diagonal is covered by at most \(16e(1+K_0/\rho)/\rho\) ideal mass. The uniform count differs by at most \(7r/2\) vertices. This is \(O_\rho(r)\) actual vertices. They are all normal outer vertices, and no designated landmark belongs to the cover because those landmarks have zero horizontal degree.
