# Every transposition, with arbitrary endpoints, for path orders at least 1150

At \(n\ge1150\), exchange any two band weights in the natural path distance matrix, leaving all other bands fixed. The permanent increases strictly. In fact its derivative is positive throughout the straight exchange. The two bands may lie anywhere and their separation can grow all the way to \(n-2\).

Use the natural scaling constants, notation, and the row-replacement proof of scaled-adjacent-exchange.md (ad0e3bbbddb7450e94b689232674e43691e3f18a). Thus \(l=1.075,m=2.56,v=4.14,b_0=1.78,\kappa=.38\); \(T=2n/[(n-1)l]\) and \(V=(m+l)T-ml\) bound the first two scale moments, and \(H=m^2+mv\). Let \(u<w\) be the exchanged bands, \(K=w-u,\ x=K/n\). The displacement sequence is zero away from \(e_u=K,e_w=-K\). The normalized, naturally scaled matrix \(B\) is evaluated at an arbitrary time \(0\le t\le1\).

The absolute column perturbation sum is at most \(4m^2x\), the maximum entry is \(b=b_0+m^2x\), and a sum over any \(r\) deleted entries is at most
\[
                D_r=\min(rb,\,rb_0+4m^2x).
\]
The column sum is \(n+h_j\), where
\(h_j=t x a_j(a_{j-u}+a_{j+u}-a_{j-w}-a_{j+w})\) with zero extension. Thus \(|h_j|\le h=2m^2x\) and \(\sum|\Delta h_j|\le16m^2x\). For the latter, the total variation of each zero-extended shifted product \(a_j a_{j+d}\) is at most \(4m^2\). The absolute difference sum of neighboring columns is at most \(W=2mT+8m^2x\).

All one-index deletion ratios at depth 65 are at most 100. A row changes on at most four coordinates, hence its \(h\)-th smallest value is at least \((h-5)_+/(2n)\): before changing entries the bound is \((h-1)_+/(2n)\). The usual two-edge insertion into a square of order \(s=n-65\) thus gives \(I=(s-10)((s-10)^2-1)/(24n^2)\), and \((m/l)(1+n/I)<100\) for \(n\ge1150\). Applying the overlap recursion at all smaller depths gives
\[
 G_r-1\le\frac{2h+D_r}{n-h-D_r}
 +\frac{n(1-\kappa)+h+8m^2x+D_r}{n-h-D_r}(G_{r+1}-1).
\]
It remains to prove \(F_u>F_w\), writing \(F_d=\sum_{i<n-d}a_i a_{i+d}c_{i,i+d}\) with scaled single-deletion permanents \(c_{ij}\) and \(z=\min c_{ij}\).

Three lower bounds apply, each in the form \((F_u-F_w)/(Kz)\ge l^2-E\). Put \(T_1=(G_1^2-1)m(m-l)\).
 
1. Telescope the adjacent cofactor differences for \(d=u,\ldots,w-1\). In the tagged row \(i=j-d\), \(n|B_{i,j+1}-B_{ij}|\le H+m^2|e_{d+1}-e_d|\). This last absolute displacement difference has average exactly \(2\) across the \(K\) gaps, also when \(K=1\). The single-coordinate argument now gives
\[
 E=T_1+\frac{G_1^2}{1-(h+b)/n}
 \left[\frac{G_2+1}{2n}\{(H+2m^2)V+16m^4x\}
       +\frac{G_2-1}{2}VW\right].
\]
2. Compare the two entire bands directly. The unweighted scale autocorrelation difference is at least \(Kl^2\). Every \(c_{ij}/z\) lies in \([1,G_1^2]\), and the sum of scale products in band \(w\) is at most \(nV_2\) with \(V_2=\min(V,(1-x)m^2)\). Therefore \(E=(G_1^2-1)V_2/x\) suffices.
3. First compare the cofactor choices in each common row. Their ratio is at most \(G_1\), so the adverse difference is at most \(G_1(G_1-1)z\). With equal cofactors in each common row, replacing them by \(z\) incurs a loss at most \(KT_1 z\). Indeed \(\sum_j(a_{j+K}-a_j)_+\le K(m-l)\) by telescoping positive increments of the unimodal scale, and the unmatched terms in band \(u\) are positive. This gives \(E=T_1+G_1(G_1-1)V_2/x\).

The checker partitions \(0\le x\le1\) into 400 closed rational cells and uses the smallest verified loss in each. It takes the upper endpoint for every increasing error, the lower endpoint where the bound decreases with \(x\), and \(n=1150\) for all dimension-dependent errors. Every deletion bound is rounded upwards using exact rational arithmetic. The largest resulting loss is at most \(1.122547618<l^2=1.155625\). The original permanent derivative is a positive factor times \(K(F_u-F_w)\), which proves the claim.
