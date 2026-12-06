# Directional vacancy under a transverse flip

For a square-free subgraph of a Boolean cube, a positive gap \(2p+v-1\) forces a change in the *fraction* of empty squares incident to a direction at a vertex. The estimate averages the empty indicators over the partner axis before taking the absolute change. It therefore continues to hold when individual faces change in opposite directions under the same flip.

## Finite cubic estimate

Choose a vertex \(x\) uniformly and axes \(i,j,k\) independently with any law \(\pi\). Let \(f_i(x)\) be the retained-edge indicator, let \(E_{ij}(x)\) indicate that the \(ij\) square is empty, and set \(E_{ii}=0\). Write
\[
 p=\mathbb E f_i(x),\quad y_i(x)=\sum_j\pi_j E_{ij}(x),\quad v_0=\mathbb E y_i(x),
 \quad a=\sum_i\pi_i^2,\quad
 \rho=\mathbb E_{x,i,k}|y_i(x)-y_i(x^k)|.
\]
For uniform axes \(v_0=(1-1/n)v\), where \(v\) is the ordinary square vacancy. For \(\varepsilon=2p+v_0-1>0\),
\[
 \rho\ \ge\ \frac{2\varepsilon}{1+2\varepsilon}(\varepsilon^2-a).                 \tag{1}
\]
In particular on diffuse axes a fixed positive price gap yields a fixed positive directional change. A fortiori it forces change of individual parallel-square statuses. Indeed Jensen gives
\(\rho\le\mathbb E|E_{ij}(x)-E_{ij}(x^k)|\). Only triples of distinct axes contribute. For uniform axes the last mean is \((n-1)(n-2)\Gamma/n^2\), where \(\Gamma\) denotes the change probability conditional on distinct axes.

In fact the two variations determine each other up to a universal factor, even on graphs with full squares. Write \(\Gamma_0=\mathbb E|E_{ij}(x)-E_{ij}(x^k)|\). Then
\[
                         \rho\le\Gamma_0\le4\rho.                            \tag{2}
\]
To prove the reverse estimate, a transition from an empty \(ij\) square to an occupied parallel square requires one of its four translated edges to be present. The probability of the event with the translated \(i\)-edge at \(x^k\) present is exactly \(\mathbb E[y_i(x)f_i(x^k)]\) by averaging \(j\). When that edge is present \(y_i(x^k)=0\), so this is at most \(\mathbb E(y_i(x)-y_i(x^k))_+=\rho/2\). The other translated \(i\)-edge has the same bound by shifting the uniform root by \(j\), and swapping \(i,j\) bounds the other two edges. Thus the probability of a forward loss is at most \(2\rho\). Reversing the \(k\) flip gives the same probability for the reverse change. This proves (2). In particular random fluctuations of the individual empty pairs cannot cancel completely after averaging the partner direction.

To prove (1), for \(0<t<1\) put \(h_i=(1-y_i/t)_+\) and \(\Delta=\mathbb E(1-y_i-h_i)\). Each \(h_i\) is invariant under flipping \(i\). Pointwise \(0\le h_i\le1-y_i\), \(y_i h_i\le t(1-y_i-h_i)/(1-t)\), and \(f_i h_i=f_i\). The last equality follows because a retained edge has zero incident vacancy. Hence \(\mathbb E[(2f_i-1)h_i]=\varepsilon+\Delta\).

Write \(\sigma_i=2f_i-1\). The square of this last mean is at most \(\mathbb E_x(\sum_i\pi_i\sigma_i h_i)^2\). The diagonal contributes at most \(a\). Conditional on a fixed geometric \(ij\) square, replace the two marks at the original root by their values at a second independent uniform corner. A single transverse bit changes with probability \(1/2\) for each mark and its own bit has no effect. Since the factors lie in \([0,1]\), the total error averaged over the ordered axes is at most \(\rho/t\), including after multiplication by the two signed edge flags. The average of \(\sigma_i\sigma_j\) over the original corner is one on an empty square, minus one on a square with exactly two opposite sides retained, and zero on the remaining square-free patterns. Discard the negative contribution. This proves
\[
 (\varepsilon+\Delta)^2\le a+\mathbb E[E_{ij}h_i h_j]+\rho/t
 \le a+\mathbb E[y_i h_i]+\rho/t
 \le a+\frac{t}{1-t}\Delta+\rho/t .
\]
Taking \(t=2\varepsilon/(1+2\varepsilon)\) cancels the linear terms and yields (1) with \(\varepsilon^2+\Delta^2-a\) in place of \(\varepsilon^2-a\).

In particular, on any sequence with \(p\to p_*\), the unrestricted cofinal maximum, vanishing \(\rho\) forces \(v_0\to0\) because \(p_*\ge1/2\). Conversely \(\rho\le2v_0\) by nonnegativity and stationarity. Thus the existence of a uniformly weighted extremizing sequence with vanishing \(\rho\) is equivalent to the cofinal sparse-vacancy witness condition. The estimate alone does not produce such a sequence.

## Ordinary subfaces and the case of constant vacancy

There is also a direct restriction argument using individual face changes. On a square-free \(m\)-cube, \(m\ge2\), write \(q_{ij}\) for the fraction of empty \(ij\) squares, \(d_{ij}=\min(q_{ij},1-q_{ij})\), and \(b_i=2p_i-1\), where \(p_i\) is the retained fraction in direction \(i\). Bars denote uniform averages over distinct axes. If either row has nonnegative bias, \(q_{ij}\le1-\max(p_i,p_j)\le1/2\). On the positive rows the signed-flag Gram matrix therefore has off-diagonal entries at most \(d_{ij}\). Jensen, with diagonal entries one, gives
\[
 \left(\overline{b_+}\right)^2\le 1/m+(1-1/m)\bar d.
\]
For every pair, \(q_{ij}\le[(-b_i)_++(-b_j)_+]/2+d_{ij}\). For \(q_{ij}>1/2\) this follows from \(p_i,p_j\le1-q_{ij}=d_{ij}\), and otherwise it follows from \(d_{ij}=q_{ij}\). Therefore
\[
 2p+v\le1+\sqrt{1/m+(1-1/m)\bar d}+\bar d.
\]
Take a uniform \(m\)-face of \(Q_n\). Inside it two independent uniform roots of an \(ij\) square disagree in vacancy with probability \(2q_{ij}(1-q_{ij})\ge d_{ij}\). Resampling each of the \(m-2\) transverse bits by independent fair flips costs \(\Gamma/2\) in mean per bit, after averaging the face and pair. Thus \(\mathbb E\bar d\le(m-2)\Gamma/2\), and
\[
 2p+v\le1+\sqrt{1/m+(1-1/m)(m-2)\Gamma/2}+(m-2)\Gamma/2.
\]
When \(\Gamma=0\), each vacancy flag is constant under all transverse changes. A pair is empty everywhere precisely when both complete rows are absent. Thus the empty direction pairs form a clique on the identically absent rows. If \(\Gamma\to0\), for any fixed \(m\) the probability that a uniform \(m\)-face violates this description tends to zero by a union bound over its finitely many faces and transverse flips. The dimension \(m\) may then increase sufficiently slowly.

## Sharp limiting density and vacancy region

On sequences with ordinary uniform axes, increasing dimension, and \(\rho\to0\), the attainable limits are exactly
\[
        0\le p\le1/2,\qquad (1-2p)^2\le v\le1-2p .                         \tag{3}
\]
By (2) the same limiting region holds for \(\Gamma\to0\). The upper price follows from (1). The lower price follows by applying the ordinary signed Gram bound to all rows,
\[
             v\ \ge\ \frac{n(2p-1)^2-1}{n-1}.
\]

For existence choose a random number \(U\in[0,1]\) with \(\mathbb E U=1-2p\) and \(\mathbb E U^2=v\). For example one can mix the constant law at the specified mean with the Bernoulli law of that mean. Use \(k=o(n)\) selector bits, with \(k\to\infty\), to approximate this distribution by equally weighted layers. In each layer turn off the first \(\lfloor(n-k)U\rfloor\) main directions and give every remaining main direction the parity of **all** other cube coordinates. Give every selector direction that full transverse parity as well. A square containing a selector mark has exactly one retained edge in that mark. The same is true of every active main direction on a face with two main marks. Consequently a square is empty exactly when its two directions are inactive main marks. Every active row has mean one half in the layer (for \(n-k\ge2\)). A selector row has unconditional mean one half. The two densities converge to the requested values. A transverse step changes vacancy only if that step is a selector, so \(\Gamma\le k/n\).

## Rooted empty triangles

A separate bound needs no square-freeness. Let \(T\) be the probability that all three pairs of three uniformly selected distinct axes are empty at the same uniform cube vertex. For \(n\ge3\),
\[
               T\ge\frac{(n-1)v^2-v}{n-2}-\Gamma .                         \tag{4}
\]
For a uniform root and first axis, let \(d\) count the other axes making an empty square there. Its mean is \((n-1)v\). The probability that two distinct partners both give empty squares is \(\mathbb E[d(d-1)]/[(n-1)(n-2)]\), at least the first term of (4). On such an empty \(ij,ik\) wedge the \(j,k\) edges at the root are absent. If the \(jk\) face is occupied, either its far \(j\)-edge is present and \(ij\) loses vacancy after the \(k\) flip, or its far \(k\)-edge is present and \(ik\) loses vacancy after the \(j\) flip. Each specified oriented loss has unconditional probability \(\Gamma/2\).

## Finite controls

The companion script computes individual rooted flags and all three transversal changes of every rooted triple. It checks the cubic argument for 6,177 graph and weight configurations, including 1,707 with positive price. The signed and marked-vacancy comparisons at positive price use integers. It also tests (4) on 6,151 graphs, the constant-vacancy description on 3,125, and transfer on 3,648 genuine random-face averages. Five selector constructions are checked edge by edge through dimension twelve.

For a check of positive price in arbitrarily large dimension, take \(n=4t\), \(t\ge2\), with \(2t\) coordinates \(X\) in \(t\) labelled pairs and \(2t\) further coordinates \(Y\). Put \(s_a=x_{a0}+x_{a1}\) mod two and \(F=\sum_{a<b}s_as_b+\sum_a x_{a1}\). In each direction \(X_i\) use \(D_iF\), and in each \(Y_j\) use \(F+\sum_{\ell\ne j}y_\ell\) mod two. Partner \(X\)-rows are complementary. Across different pairs their derivatives are one. On mixed pairs the derivative of the \(Y\) row equals the value of the \(X\) row, and the \(Y\)-rows all flip across other \(Y\)-marks. The graph is square-free, all rows are balanced, and \(v_0=1/8\) because a cross pair is vacant with probability \(1/4\) and no pair on one side is vacant. For each \(Y\) direction, its vacancy degree is \((1-f_i)t/n\), since exactly \(t\) of the \(X\) rows are absent at every root. The contribution from two distinct \(Y\) marks alone gives \(\rho\ge(2t-1)/(32t)\). Thus (1) has a positive right side on this family once \(n>64\). The replay directly checks the physical graphs in dimensions eight and twelve.
