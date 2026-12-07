# Linear triangle removal near the sparse-set threshold and the optimal quadratic remainder

Let \(G\) be a finite graph with positive probability weights, \(T\) its unordered triangle mass, \(D=\sum_vw_v(1/3-d(v))_+\), and \(\beta_q\) its minimum unordered edge mass on a physical fractional \(q\)-set. Use
\[
 q\in[6249/12500,6251/12500],\quad L(q)=(5q-2)/25,\quad
 K(q)=25q^2(4/5-q),\quad \kappa_0=10^{-10^{10^{133}}}.
\]
For a simple uniform graph \(T=\#K_3/n^3\). All edits below are unordered edge masses. Assume \(D\le\kappa_0/2\) and \(0\le T\le T_0\), where an explicit choice of \(T_0>0\) independent of \(q,n\) is given below.

1. If \(\beta_q\ge L(q)-e,\ 0\le e\le10^{-8}\), there is an actual five-part partition with missing compatible mass \(M\le21e+1867T\) and extra mass \(F\le2.03e+390T\). Deleting the extra edges leaves a five-cycle-mappable, hence triangle-free, graph. At or above the threshold \(L(q)\) this is **linear triangle removal** below the usual one-third minimum-degree boundary.
2. Every graph under the stated \(D,T\) bounds satisfies the finite inequality
\[
           \beta_q(G)\le L(q)+K(q)T+10^{11}T^2 .
\]
There are genuine even-order graphs with \(\delta>n/3,\ T\downarrow0\) whose positive excess beyond \(L(q)+K(q)T\) is of order \(T^2\); the order of the remainder cannot be decreased.
3. Let \(\rho=\sum_vw_v d(v)\) and \(s=\max_v|d(v)-\rho|\). With \(v=5(q-1/2)\), the regular coefficient \(K_{\rm reg}(q)=\tfrac54(\tfrac32-|v|)(1-4v^2/5)/(1-v^2)\) satisfies
\[
 \beta_q(G)\le L(q)+K_{\rm reg}(q)T+10^{11}T^2+200000\,sT.
\]
In particular the quadratic error estimate holds uniformly on exactly regular graphs at their previously computed sharp slope. The weighted upper bounds give the same upper bounds on \(\lfloor qn\rfloor\)-vertex subsets of uniform graphs.

The restriction on \(\beta_q\) in the linear removal statement is essential to this argument. Fox and Wigderson show that below the one-third minimum-degree threshold even polynomial triangle removal fails without additional conditions. Their result concerns all graphs at the given minimum degree. [Fox and Wigderson, *Minimum degree and the graph removal lemma*](https://arxiv.org/abs/2105.09194).

## Entering a fixed five-cycle neighbourhood

Put \(r=\kappa_0/16\), \({\rm twr}(1)=2,\ {\rm twr}(j+1)=2^{{\rm twr}(j)}\). One may take
\[
     H=\lceil1000\log_2(2/r)\rceil+10,\qquad
     T_0=\min\{10^{-12},[12\,{\rm twr}(H)]^{-1}\}.
\]
Fox's triangle removal theorem with deletion tolerance \(r/2\) supplies a triangle-free subgraph obtained by deleting edge mass at most \(r\). The displayed height exceeds the theorem's \(5\cdot3^4\log(2/r)\); the factor 12 allows both labelled and unordered counting and a strict margin. For rational capacities take a uniform twin blow-up. If its deletion subdivides twins, pick one uniform representative per original vertex independently. The surviving representative graph is triangle-free and its expected deleted mass is the blow-up deletion cost. For real capacities approximate rationally; the original support admits only finitely many deleted edge sets. A constant-set subsequence gives the assertion under the given spare factor and deletion tolerance. [Fox, *A new proof of the graph removal lemma*, Theorem 1](https://doi.org/10.4007/annals.2011.174.1.17).

The resulting graph has shortfall at most \(D+2r\le\kappa_0\) and minimum \(q\)-cost at least \(L(q)-e-r\). Apply the [effective local-density theorem](Effective-local-density-interval.md). On its actual original partition of weights, the graph \(G\) has
\[
   M_0\le40(e+r)<4.1\cdot10^{-7},\qquad
   F_0\le(1200/199)(e+r)+r<7\cdot10^{-8},
   \qquad |w_i-1/5|\le425(e+r).
\]
We use the cyclic label order in which compatible class pairs differ by \(\pm2\). At vertex \(v\) put \(z_j=\mu(N(v)\cap C_j)\), and let \(t_v\) be its unordered incident triangle mass without the weight of \(v\); thus \(\sum_v w_v t_v=3T\). The quantity \(E(z)=\sum_jz_jz_{j+2}\) is at most \(t_v+M_0\), since every compatible pair among these neighbours gives an actual triangle or a missing compatible edge. The [sharp pentagon cover inequality](Mean-shortfall-local-density.md) shows that the mass outside the best independent pair is at most \(\sqrt{9(t_v+M_0)/5}\).

Reassign each vertex whose original outside degree exceeds \(1/200\) to a label having this best independent neighbour pair. The reassigned mass is at most \(400F_0<0.000028\). Each final part is in \([0.199,0.201]\). Call the new missing and extra masses \(M,F\), and let \(B\) consist of all vertices whose *final* outside degree \(d_+(v)>1/100\). Such a vertex had to be reassigned. The change of its neighbours' labels gives
\[
 t_v\ge (5/9)(d_+(v)-0.000028)^2-M_0,\qquad d_+(v)\le185\,t_v .
\]
For the second inequality divide by \(d_+(v)\) and use \(d_+(v)\ge0.01\) and the bound on \(M_0\). Write \(p=w(B)\); then \(p\le55500T\). Triangle counting improves the integrated bound: \(\sum_{v\in B}w_vt_v\le T+p^2/2\le1.01T\). Indeed a triangle on \(k\) marked vertices contributes multiplicity \(k\), its excess beyond one is at most \(\binom k2\), and each marked pair has common-neighbour mass at most one. Consequently extra edges incident to \(B\) have total mass at most \(185(1.01)T\).

Every other extra edge has common template neighbours of mass at least \(0.199\). Charge each such wedge to an actual triangle or a missing edge incident to a low-outside-degree endpoint. The triangle is counted at most three times, a missing edge at most \(0.02\) times in neighbour mass. This gives
\[
       F\le (20/199)M + fT,\qquad f=185(1.01)+3000/199.
\]
The ten directed physical selectors in the [local-density estimate](Mean-shortfall-local-density.md) are feasible throughout the stated interval and the stated class-size range. Their nominal expected template cost is at most \(L(q)\). Their cost accounts for every missing compatible pair with coefficient at least \(12/125\) and every extra pair with coefficient at most \(23/50\). Hence
\[
         -e\le\beta_q-L(q)\le-(12/125)M+(23/50)F .
\]
Solving these two scalar inequalities gives the stated bounds on \(M,F\). Each nominal selector has template cost at least \(L(q)-F-e\), and its average is at most \(L(q)\), so no nominal cost exceeds \(L(q)+9(F+e)\). In the present label order the two costs out of \(i\) are \(w_i(q-w_i-w_{i+1})\) and \(w_i(q-w_i-w_{i-1})\). Hence \(w_i|w_{i+1}-w_{i-1}|\le10(F+e)\); these five comparisons form a cycle on all labels. Thus each class differs from its mean \(1/5\) by at most \(12(F+e)/0.199\), using the mean distance \(6/5\) around the five-cycle.

## Controlling the second-order error in the physical half

For the upper bounds assume \(\beta_q\ge L(q)\), as otherwise they hold immediately. Take \(e=0\) above, so \(F\le390T,\ M\le1867T,\ p\le55500T\) and \(|w_i-1/5|\le a=24000T\). Write \(u=5q-2\). For each uniform choice of \(i\in\mathbb Z/5\), \(d=\pm1\) let \(a_j^\pi\) be the class fractions filling \(i,i+d\) and taking fraction \(\lambda=(q-w_i-w_{i+d})/w_{i+2d}\) of the pivot class \(i+2d\). The remaining two fractions are zero. The ten genuine \(\lambda\)'s lie in \([0.48,0.52]\) and \(|\lambda-u|\le h=320000T\). The pair-product coefficient differs by at most \(2h\) from its value at five equal classes.

On unmarked vertices let \(M_{UU}\) denote the missing mass and \(T_{UUU}\) the actual unordered triangle mass. At balanced class weights the expected pair-product coefficient \(Q\) is \(u/5\) on compatible pairs, \((1+u)/5\) on distinct incompatible pairs and \((2+u^2)/5\) on equal classes. For a low-low extra edge let \(c_0=1/5\) or \(2/5\) be its balanced common-neighbour class mass, according as its two labels are distinct or equal. In both cases \(Q\le(1+u)c_0\). Its actual unmarked common template mass is at least \(c_0-2a-p>0.19\); thus its actual expected pair-product coefficient divided by that mass is at most \(\ell=1+u+5\cdot10^6T\). Charge wedges using only unmarked vertices. A genuine triangle with both of its other edges compatible has just one extra edge, so is counted at most once. Each missing edge receives at most \(0.02\) in charges. The expected contribution of all discrepancies on unmarked pairs, still with the nominal selectors, is at most
\[
          \ell T_{UUU}+[0.02\ell-u/5+2h]M_{UU}
          \ \le\ K_* T_{UUU}
\]
for either \(K_*=K(q)\) or \(K_{\rm reg}(q)\): the square bracket is negative and \(\ell<1.51<1.87<K_*\).

For a marked vertex set \(s_v^\pi=\sum_j a_j^\pi z_j(v)\), using its **actual** neighbour masses in the final partition. Change its selected fraction to \(b_v^\pi=\mathbf1[s_v^\pi\le1/5]\). Let \(\Delta=\sum_{v\in B}w_v(b_v^\pi-a_{j(v)}^\pi)\). Correct the unmarked pivot class, of mass \(m>0.198\), by changing its common fraction by \(-\Delta/m\). Since \(|\Delta|\le p\) this stays in \([0,1]\) and gives mass exactly \(q\) on the original vertices.

The following accounting records all changes at the actual physical partition. Relative to the full nominal template, keep the unmarked-pair discrepancies just bounded. In the unmarked template the pivot sees only the full adjacent class among the three selected classes. Its selected neighbour mass differs from \(1/5\) by at most \(a+p\). Thus the pivot correction contributes \(-\Delta/5\) with error at most \(p(a+p)\). The extra change on unmarked discrepancies is at most \(2p(F+M)/m\) because neither of the two endpoint coefficients changes by more than \(p/m\). The marked-to-unmarked actual edges contribute at most \(\sum_{v\in B}w_v b_v^\pi s_v^\pi+p^2\), allowing the pivot change. All actual marked pairs contribute at most \(p^2/2\). Subtracting the old nominal template edges involving a marked vertex gives \(-\sum_{v\in B}w_v a_{j(v)}^\pi s_{j(v)}^{K,\pi}\) with a double-count correction at most \(p^2/2\), where \(s_j^{K,\pi}\) is the nominal selected-neighbour mass at template label \(j\).

After including \(-\Delta/5\), the sum per marked vertex becomes
\[
  -(1/5-s_v^\pi)_+ + a_{j(v)}^\pi(1/5-s_{j(v)}^{K,\pi}).
\]
In the first term replace \(\lambda\) by \(u\) at cost at most \(h\). In the second replace the pivot by \(u\) and the nominal capacities by \(1/5\) at cost at most \(2h+2a\); its exact mean then equals \(q/5-2L(q)=(2-u)/25\). Clip each coordinate of \(z\) to \(1/5\), obtaining \(\bar z\). The hinge changes by at most \(3a\) and \(E(\bar z)\le E(z)\le t_v+M\). The [sharp five-variable hinge inequality](Sharp-triangle-supersaturation-mass.md) on this box bounds the resulting ideal mean by \(K(q)E(\bar z)\). All errors have therefore been bounded in the physical units of the original graph.

Finally \(T_{UUU}+\sum_{v\in B}w_vt_v\le T+p^2/2\), by the same pair charge as before. Combining the two types of vertices gives the uniform upper excess beyond \(L(q)+K(q)T\) of at most
\[
    p\{K(q)M+3h+6a\}+[3+K(q)/2]p^2+2p(F+M)/0.198
      <10^{11} T^2 \quad (T>0).
\]
At \(T=0\) use the effective triangle-free theorem directly. The [positive second-order example](Sharp-triangle-supersaturation-mass.md) has exceptional mass \(t\) and \(T\sim t/(125q^2)\); its coefficient of \(t^2\) beyond \(L(q)+K(q)T\) is uniformly positive on the entire interval. Taking physical finite approximations with discrepancy \(o(t^2)\) preserves this order and the strict degree lower bound.

## Regular and nearly regular graphs

The original ordered density differs from the complete template density by at most \(2(F+M)\); the latter differs from \(2/5\) by at most \(10a^2\), because the linear term cancels when the five class deviations sum to zero. Thus \(|\rho-2/5|\le5000T\). The total of the true coordinates \(z_j(v)\) differs from \(2/5\) by at most \(5000T+s\). After clipping to \(1/5\) this difference is at most \(125000T+s\). Within the five-coordinate box one can fill or remove exactly that amount to obtain \(\tilde z\) of total \(2/5\).

Both the ideal hinge and \(E(z)\) are 1-Lipschitz for the one-norm on this box: each hinge is an average of forms whose coordinate slopes have magnitude at most one, and each derivative of \(E\) is at most \(2/5\). Apply the [regular tangent inequality](Regular-triangle-supersaturation.md) at \(\tilde z\). Relative to the unrestricted proof this costs at most \(3(125000T+s)\) per marked mass, since \(K_{\rm reg}<2\). Use \(p\le55500T\); this is within the stated \(10^{11}T^2+200000sT\) upper error. All arguments use fractional box selectors of the prescribed mass; concavity along a two-coordinate transfer leaves at most one fractional coordinate and rounding it down gives an actual floor-sized set.

[Exact rational coefficient checks](endpoint/verify_quadratic_triangle_remainder.mjs) · [Replay](endpoint/quadratic-triangle-remainder-replay.json).
