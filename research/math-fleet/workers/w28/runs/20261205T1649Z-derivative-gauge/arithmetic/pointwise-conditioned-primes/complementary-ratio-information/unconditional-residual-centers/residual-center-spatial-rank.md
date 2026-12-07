# Residual fixed centers with superpolynomial independent-mixture complexity in the actual Euler law

For independent prime bits of mean \(1/p\), write \(Z=\sum B_p w(p),\ w(p)=\log(p/(p-1))\), and \(Z_Y\) for the sum through \(Y\). For a fixed \(y>0\), let \(Q_{y,Y}\) be the ordinary prefix law conditioned on the FULL infinite sum lying in \([y,y+1/Y]\). In every interior interval there is a dense \(G_\delta\) set of fixed centers with this property: for each finite \(\kappa>0\), at arbitrarily large integer \(Y\) every mixture of \(\le Y^\kappa\) products of the individual prime bits differs from \(Q_{y,Y}\) by at least \(c_\kappa>0\) in total variation. The sequence can simultaneously have \(Y\Pr(Z\in[y,y+1/Y])\to\infty\). The same assertions hold in ratio coordinates with the original one-sided additive windows \([x-1/Y,x]\), locally uniformly in the constants on compact interior sets. No derivative assumption enters this theorem. In particular the high complexity caused by genuine spatial conditioning cannot on its own contradict a candidate derivative. The displayed diverging densities exclude finite differentiation at the constructed centers.

## The shell around a fixed anchor

Write \(z_b=-\log(\varphi(b)/b)\) for fixed squarefree \(b\), including \(b=1\). The exact shell estimate for fixed \(0<A<B<\infty\) is
\[
 \Pr(z_b+A/P<Z\le z_b+B/P)
 \sim {e^{-\gamma}\log(B/A)\over\varphi(b)(\log P)^2}.
\]
This follows from Tenenbaum and Toulmonde, *Sur le comportement local de la répartition de l'indicatrice d'Euler*, Functiones et Approximatio 35 (2006), 321–338, pp. 322–324, DOI 10.7169/facm/1229442631. Their introduction gives the fixed-anchor transfer with factor \(K(t)=\sum_{\varphi(n)/n=t}1/n\) and error smaller than every inverse log, referring to Toulmonde's earlier theorem; their Theorem 1.2 gives \(1-G(1-\epsilon)=e^{-\gamma}/\log(1/\epsilon)+O(1/\log^3(1/\epsilon))\). Apply at \(\epsilon=1-\exp(-A/P),1-\exp(-B/P)\) and subtract. The squarefree support of an attained \(\varphi(n)/n\) is unique: after removing identical prime factors, the largest remaining prime occurs only in its own denominator. Thus \(K(\varphi(b)/b)=\sum_{\mathrm{rad}(n)=b}1/n=\prod_{p\mid b}(p-1)^{-1}=1/\varphi(b)\). The leading constant after factoring out \(1/\varphi(b)\) is independent of the seed; the onset in \(P\) may depend on it.

## Picking one full-law window with many supported prime patterns

Use integer \(P\to\infty,\ Y=P^3,\ h=1/Y\). Take one prime \(p_1\in[P,2P]\), and each \(p_i\) (\(2\le i\le k\)) in its own fixed interval \((P^{a_i},P^{b_i}]\) with \(1<a_2<b_2<\cdots<a_k<b_k<3/2\). Let the prefix have exactly the seed primes and those \(k\) primes, and independently require \(T=Z-Z_Y\le h/8\). Its mass is asymptotic to
\[
 {e^{-\gamma}\log 2\over 3\varphi(b)(\log P)^2}
       \prod_{i=2}^k\log(b_i/a_i).
\]
Indeed the all-empty prefix probability is asymptotic to \(e^{-\gamma}/(3\log P)\); insert bits by their exactly independent odds \(1/(p-1)\), and take \(P\) beyond all seed primes. The prime number theorem gives odds \(\sim\log 2/\log P\) on the first octave; Mertens gives the fixed positive sums on each other band. The omitted tail has ordinary mean \(O(h/\log Y)\), so the tail condition costs \(o(1)\) relatively. Such \(Z_Y\) lies in \(z_b+[0.49,1.1]/P\) for large \(P\).

Partition this last interval using cells of length \(h/8\), allowing full cells across its endpoints. For each relevant inner cell \([l,l+h/8)\), use the full-law window \(W_l=[l-h/8,l+7h/8]\). It contains the inner cell plus every allowed tail. Let \(s_l\) be the above sector mass tagged by its inner cell, \(u_l=\Pr(Z\in W_l)\). Then \(s_l\le u_l\), and the sum of all \(u_l\) is \(O(1/(\varphi(b)\log^2P))\): at most 9 of these windows overlap and all lie inside \(z_b+[0.4,1.2]/P\). There are \(O(Y/P)\) cells. It follows that at some \(l\)
\[
 s_l/u_l\ge c,\qquad u_l\ge c P/(Y\varphi(b)\log^2P)
\]
with \(c>0\) depending only on the chosen bands. In detail, excluding cells below a sufficiently small multiple of the mass threshold loses at most one quarter of \(\sum s_l\); excluding cells with a sufficiently small sector fraction loses at most another quarter by the bound for \(\sum u_l\). Seed factors cancel.

## A spatial fiber bound on prime identities

Consider the subprobability on the actual prefix posterior for \(W_l\) tagged by that inner cell, the exact seed-plus-marks pattern and the small omitted tail. It has mass at least \(c\). The largest mass of an individual tuple is at most
\[
 \epsilon_P\le C(\log P)\,{Y\over P^{2+\sum_{i=2}^k a_i}}.
\]
Use its prior prefix probability \(\ll1/(\varphi(b)\log P\, P^{1+\sum a_i})\) divided by the lower bound on \(u_l\). Given the other \(k-1\) primes there is at most one choice of the remaining prime in the inner cell: consecutive integer arguments through \(P^{b_k}\) differ in \(w\)-value by at least \(P^{-2b_k}\) and \(2b_k<3\). The first octave also meets this bound eventually. Thus all the coordinate-deletion projections of the feasible tuples are injective.

Compare with a product component and write \(v_i(p_i)\) for its probability of selecting precisely prime \(p_i\) within the corresponding band, summing to \(\le1\). The required complement is one fixed assignment, whose comparison mass is \(\le1\). For the feasible tuple set \(\mathcal F\), Hölder gives
\[
 \sum_{\mathcal F}\prod_i v_i(p_i)^{(k-1)/k}
 \le\prod_i\left(\sum_{\mathcal F}\prod_{j\ne i}v_j(p_j)\right)^{1/k}\le1
\]
by the injective projections. Bounding a cell minimum by its weighted geometric mean and summing over \(K\) components gives overlap on the tagged sector at most \((K\epsilon_P)^{1/k}\), also for arbitrary within-band laws if the blocks are mutually independent. The full TV error is at least \(c-(K\epsilon_P)^{1/k}\), since the tagged submeasure is dominated by the actual law. Choose \(k\) and bands so \((2+\sum_{i=2}^k a_i)/3-1>\kappa\). This allows arbitrary finite \(\kappa\). The bound then exceeds \(c/2\) for \(K\le Y^\kappa\) at all sufficiently large selected windows. In addition \(Y u_l\ge cP/(\varphi(b)\log^2P)\), which can be made arbitrarily large at each fixed seed.

## From nearby windows to fixed centers

For fixed \(Y\) the finite-dimensional conditional prefix vector is continuous in the window center wherever its denominator is positive. Each prefix numerator equals its ordinary mask weight times a translate of the distribution function difference of the omitted tail. That tail is atomless: an atom would give an atom in the continuous full law by independently emptying the finite prefix. The distance to the entire class of \(K\)-component product mixtures is 1-Lipschitz in TV. Thus strict TV and mass inequalities at the selected center persist in a neighborhood. Attained log anchors are dense in \((0,\infty)\), for the terms \(w(p)\) decrease to zero with divergent sum; greedy finite subsums approximate every positive target. Inside any open interval choose an attained anchor, then take \(P\) large enough that the selected centers and a neighborhood stay in it and that both \(Y\) and \(Y u_l\) exceed any prescribed \(N\). The union of these good open sets is dense for each \(N,\kappa\). Intersect over \(N\) and the positive integer \(\kappa\), using the same \(c_\kappa/4\) within each exponent. This gives the claimed residual set of single centers. The proof makes no claim that their finite derivative exists. If a TV-consistent product mixture is assigned to these centers, \(\limsup\log K/\log Y=+\infty\).

For additive ratio windows \([x-h,x]\), keep the start \(y=-\log x=l-h/8\) and take log-width \(-\log(1-e^yh)\). On any fixed compact interior \(y\)-interval this lies between \(h\) and \(C h\), so the same sector fits and overlap multiplicities are uniformly bounded on that interval. The shell, atom and continuity arguments remain valid with these constants. Exhaust compact subintervals (or use a countable open cover) for the local residual statement.

The separate W28 paper on physical-scale mixtures at a proposed finite positive derivative, 6504f61ea1f377a1a0fd2f875066eedf37e7ded1, gives an all-scale necessary condition by a different argument. Here a residual set exhibits the phenomenon through actual high-density windows. The finite companion replay checks the spatial fiber calculation on an exactly enumerated Euler prefix; it is not a numerical test of the asymptotic shell expansion.
