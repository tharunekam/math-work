# A quantitative five-cycle inverse for approximate cyclic and Kneser representations

Write \(\beta_q(G)\) for the minimum unordered physical edge mass at selected mass \(q\), and \(L(q)=(5q-2)/25\). Consider any of the following hypotheses on a finite triangle-free weighted graph \(G\).

* Its approximate cyclic representation satisfies the [mean-deficit cyclic hypotheses](Mean-deficit-cyclic-halves.md): a deletion of mass \(\xi\le10^{-42}\) places it below a cyclic completion with integrated degree shortfall at most \(10^{-42}\).
* It satisfies the [integrated three-color hypothesis](Integrated-three-color-window.md), with the actual mean degree shortfall plus twice the monochromatic mass at most \(10^{-132}\).
* It has a possibly partial and approximate map to a finite host whose triangles are edge-disjoint, under the [explicit mean-shortfall bound](Mean-shortfall-edge-disjoint-triangle-hosts.md). This includes the stated Kneser and measured-marked conditions.

In each case, \(\beta_{1/2}(G)\ge 1/50-2\cdot10^{-9}\) implies that deleting original edges of unordered mass at most \(6.14\cdot10^{-7}\) yields a graph homomorphic to \(C_5\). This is an edit conclusion on the original weighted graph even in the absence of a pointwise degree bound.

Consequently \(\beta_q(G)\le L(q)\) whenever \(|q-1/2|\le5\cdot10^{-9}\), with equality precisely for the balanced complete five-cycle up to splitting twins. If in addition \(\beta_q(G)\ge L(q)-d\) for \(0\le d\le4\cdot10^{-10}\), there is a physical five-part partition with at most \(40d\) missing allowed edge mass, at most \(1200d/199\) extra edge mass and every part within \(425d\) of one fifth. The total edit mass is at most \(47d\). In the near-half branch where the deletion conclusion holds, the [original degree-free local-density theorem](../Mean-shortfall-local-density.md) gives its whole stated interval \(|q-1/2|\le1/12500\). The smaller interval above is unconditional within these three hypotheses.

## Passing a near-optimal lower bound through the cyclic argument

Put \(e=2\cdot10^{-9}\). In [the cyclic proof](Mean-deficit-cyclic-halves.md) keep \(\gamma=10^{-18}\) and \(\tau=10^{-24}\) as upper bounds. Use the wider initial error budget \(\theta=4\cdot10^{-9}\). After breaking small sites and symmetrizing opposite pairs, the inherited lower bound is at least \(1/50-\theta\), since \(e+\xi+\gamma+5\tau<\theta\). The density lower bound still exceeds \(3/10\). The independence upper bound \(\alpha\le2/5+7\theta\) follows throughout this range: for \(\alpha=2/5+x\ge2/5\), Razborov's bound is \(1/50-3x/20-x^2/2\) until an independent half exists.

Every repaired column of mass at least one half again contradicts its physical upper \(399/20000\), because \(399/20000<1/50-\theta-10\tau\). Write \(\theta'=\theta+2\tau\). For the intermediate range \(49/200\le u\le1/3\) the loss \(8\theta'\) is still below the original slack \(1/70000\). In the two high-\(u\) alternatives the upper bounds \((7/30+7\theta')/12\) and \((7/12)^2/24\) are both below \(1/50-\theta'\). Hence all the original large-phase exclusions continue to apply.

In the ambiguous seam the original estimate \(I(u)\le1/50-u/12000\) now gives
\[
                  u\le12000(8\theta+3\tau)<1/1000 .
\]
Evaluating the monotone density estimate at \(39/100\) makes its correction vanish since \(1/1000+1/3+2\tau<39/100\), and \((39/100)^2/8<1/50-\theta\). Thus \(\rho>39/100\), and the correction vanishes at the actual density too. In the unambiguous case the correction was already zero. From \(\rho^2/8\ge1/50-\theta\) we obtain \(\rho\ge2/5-20\theta\); the previous upper bound \(\rho\le2/5+7\theta-P(1/15-\tau)\) forces \(P\le410\theta\) for the total remaining full-column mass.

Break the remaining full columns on the original capacities. The deleted edge mass into an Andrásfai-mappable subgraph is at most
\[
          \omega=\xi+\gamma+(410\theta)^2<3\cdot10^{-12}.
\]
Completing its image yields a physical lower bound \(1/50-(e+\omega)\). Its ordered density is at least \(2/5-11(e+\omega)\) by the interval estimate, and its independence ratio is at most \(2/5+7(e+\omega)\). Apply the [degree-free stripping calculation](../Subthreshold-Andrasfai-recognition.md): the mass \(s\) at degree at most \(17/50\) satisfies \(s\le306(e+\omega)\), since \(\alpha-\rho\le18(e+\omega)\) and \(\alpha-17/50>1/17\). On the rescaled remaining support the minimum degree exceeds \(1/3\), the independence ratio is below \(17/42\) and the ordered density exceeds \(347/882\). These inequalities force the five-cycle image by the capped-simplex result in the same proof. The original graph therefore costs at most
\[
                  \omega+306(e+\omega)<6.14\cdot10^{-7}
\]
to make five-cycle-mappable.

The three-class theorem constructs an original cyclic deletion and a completion satisfying both cyclic shortfall bounds, so it inherits the assertion. For the edge-disjoint-triangle host proof, the small-codegree branch gives the required three-class hypothesis directly. In the other branch the restored normalized bounded host has half minimum at least \(1/50-e-\tau-\epsilon>1/50-10^{-6}\), using the notation of that proof. The same bounded-host inverse and the original deletion of cost \(\tau+\epsilon\) give the five-cycle conclusion. The quantitative near-optimal lower bound replaces the strict-counterexample assumption in both branches.

## The local-density conclusion

If \(q=1/2-r\), monotonicity gives \(\beta_{1/2}\ge\beta_q\). If \(q=1/2+r\), extending an optimal physical half by mass \(r\) costs at most \(r/2+r^2/2\), and hence \(\beta_{1/2}\ge\beta_q-r/2-r^2/2\). Thus \(\beta_q\ge L(q)-d\), with the displayed uniform bounds on \(r,d\), implies \(\beta_{1/2}\ge1/50-e\): the possible losses are \(r/5+d\) and \(3r/10+r^2/2+d\), respectively. The original five-cycle deletion costs less than \(10^{-6}\). The [one-sided local-density and stability theorem](../Mean-shortfall-local-density.md) now applies. In particular any violation of the claimed upper bound would itself trigger that theorem with \(d=0\), a contradiction.

[Exact rational scalar checks](verify_marked_host_inverse.mjs) · [Replay](marked-host-inverse-replay.json).
