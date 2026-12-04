# The full transform outside a fixed first-pole cap at linear long dimension

Fix $\epsilon>0$ and $0<\eta\le1/2$. Define
\[
 G=1+\epsilon^{-1},\qquad D=2(G+1)/\eta,\qquad
 B=1+8D,\qquad M=96D e^B.
\]
For **every rank** $k\ge1$, if $n\ge(1+\epsilon)k$ and $m\ge4Mk$, then the
natural matching transform and numerator have no zero on
\[
 |u|\le1,\qquad |1-u|\ge\eta.
 \tag{1}
\]
The transform on this closed set means rational continuation; the original
integral is included on $|u|<1$. In particular, for each fixed $\rho<1$,
choosing $\eta=\min(1/2,1-\rho)$ proves the full centered disk $|u|\le\rho$
at a threshold linear in $k$. The long-dimension coefficient grows when
the deleted cap shrinks. This does not supply one linear threshold for the
entire open unit disk. The proof treats the actual full transform.

## Use survival through the last horizon as the reference

Use the independent horizons and conditional one-particle recursion from
the [interval expansion](INTERVAL_JUMP_CLUSTER_EXPANSION.md). Write
\[
 C=m/k,\quad s_\ell=m-\ell,\quad
 w_\ell=mn/[k(n-k+\ell)],\quad A_\ell=\ell w_\ell/m,\quad
 a_\ell=1-uw_\ell,\quad K_\ell=1/a_\ell,\quad
 T_\ell=s_\ell+\ell a_\ell=m(1-uA_\ell).
\]
The $w_\ell$ decrease, satisfy $C\le w_\ell\le CG$, and $0<A_\ell\le1$.
Write $H_\ell$ for the independent $\operatorname{Exp}(s_\ell)$ horizons.
Conditioned on these horizons the transform is $\prod_{i=1}^k X_i$,
where $X_i=K_i+(X_{i+1}-K_i)e^{-a_iH_i}$ and $X_{k+1}=1$.
For now assume $|u|\le1$, $|1-u|\ge\eta$ and $C|u|\ge M$.
Then the following divisions are regular.

Set $V_j=\exp(-\sum_{\ell=j}^k a_\ell H_\ell)$. The exact telescoping sum
for $X_i$ can instead be written
\[
 X_i=(1-K_k)V_i\left[1+\sum_{j=i}^k z_{ij}V_j^{-1}\right],
 \quad z_{ii}=\frac{K_i}{1-K_k},\qquad
 z_{ij}=\frac{K_j-K_{j-1}}{1-K_k}\quad(j>i).
\]
Each birthplace $i$ may choose at most one correction $(i,j)$. It covers
the **terminal stages** $j,\ldots,k$. For a configuration write $N_\ell$
for the number of its corrections covering $\ell$; $0\le N_\ell\le\ell$.
With an auxiliary activity multiplier $v$ define the finite sum
\[
 Z(v,u)=\sum_{\rm allowed}\prod_{(i,j)}v z_{ij}
                     \prod_{\ell=1}^k(1+N_\ell c_\ell)^{-1},
 \quad c_\ell=\frac{uw_\ell-1}{m(1-uA_\ell)}.
\]
Integration over all horizons gives
\[
 F(u)=(1-K_k)^k\prod_{\ell=1}^k\frac{s_\ell}{T_\ell}\ Z(1,u).
 \tag{2}
\]
Indeed the baseline tilt $\prod_iV_i$ changes rate $s_\ell$ to $T_\ell$.
The corrections change it to $T_\ell-a_\ell N_\ell$. These identities also
follow as rational identities from an interval of regular real arguments.

## Uniform estimates for the complemented activities

Let $h=1/(C|u|)\le1/2$ and $d_j=1/(uw_j)$. These numbers lie on one ray
with nondecreasing moduli and $|d_k|=h$. Since $K_j=-d_j/(1-d_j)$,
\[
 |K_i|+\sum_{j=i+1}^k|K_j-K_{j-1}|
 \le2|d_i|+4(h-|d_i|)\le4h.
\]
Also $|1-K_k|=|1-d_k|^{-1}\ge2/3$. Thus the total absolute activity
at a given birthplace is at most $\lambda=6/(C|u|)$.

For $0\le A\le1$ and $|u|\le1$,
$|1-u|\le |1-Au|+(1-A)|u|\le2|1-Au|$.
Consequently $|c_\ell|\le D/k$ on (1). Another identity controls the
attractive part of the interaction:
\[
 \ell c_\ell=\frac{1-\ell/m}{1-uA_\ell}-1,\qquad
 \ell\max(0,-\Re c_\ell)\le(1+\ell/m)/2\le3/4 .
 \tag{3}
\]
Here $\Re(1-uA_\ell)^{-1}\ge1/2$, and $m\ge2k$. In particular,
$\Re(1+N_\ell c_\ell)\ge1/4$.

## A stable gas with hard-core birthplaces

For every stage use jump points $(\ell,t)$ of measure $e^{-t}dt/t$,
truncated initially to $\tau\le t\le L$ with $0<\tau<L<\infty$.
Correction particles have activities $v z_{ij}$ with $|v|\le1$.
Two corrections from the same birthplace have hard-core interaction
(pair Boltzmann factor zero). A correction covering $\ell$ and a jump
$(\ell,t)$ have potential $c_\ell t$ and Boltzmann factor $e^{-c_\ell t}$.
All other pair potentials vanish.

Use Poghosyan and Ueltschi, [Abstract cluster expansion with applications
to statistical mechanical systems](https://arxiv.org/pdf/0811.4281),
Theorem 2.1 with Assumptions 1 and 2′. The stability requirement is
$\prod_{\alpha<\beta}|e^{-U_{\alpha\beta}}|\le\exp(\sum b_\alpha)$.
Choose $b=0$ for corrections and $b(\ell,t)=3t/4$. A tuple with a
hard-core conflict has zero product. For every other tuple the number
of corrections meeting stage $\ell$ is at most $\ell$, so (3) bounds the
total attractive contribution at each jump by its $b$. This proves
stability even with repeated jumps.

The second criterion is $\int |\bar U(x,y)|e^{d(y)+b(y)}d|\mu|(y)\le d(x)$,
where $\bar U=1$ at a hard-core interaction and equals $U$ elsewhere.
Set $d=B$ for corrections and $d(\ell,t)=t/8$ for jumps. The total bound
at a jump is $k\lambda e^B(D/k)t\le t/16$. At a correction, competition
at its own birthplace costs at most $\lambda e^B\le1$. Interactions with
the at most $k$ covered stages cost at most
\[
 \sum_{\ell\ {\rm covered}}\frac Dk
       \int_0^\infty e^{-t+(3/4+1/8)t}\,dt\le 8D .
\]
This proves the criterion since $B=1+8D$ and $\lambda e^B\le1/(16D)$.
The theorem's auxiliary integrability of $e^{d+2b}$ holds on each
two-sided cutoff. Its fixed-root estimate uses $b=0$ at correction roots.

The truncated partition function is the exponential of the connected
sum. Isolated jumps contribute exactly the total mass of the truncated
jump measures to that logarithm. Remove these terms, equivalently dividing
the partition function by the empty Poisson normalization. Every remaining
connected term contains a correction. Distinguishing one such vertex and
applying the fixed-root estimate (2.9) bounds the total absolute connected
sum by $k\lambda e^B$, uniformly in both cutoffs. Summing freely over all
jumps at each fixed correction configuration now gives
\[
 \exp\left(\sum_\ell\int_\tau^L
              (e^{-N_\ell c_\ell t}-1)e^{-t}\,\frac{dt}{t}\right).
\]
As $\tau\downarrow0$ and $L\uparrow\infty$ this converges to
$\prod_\ell(1+N_\ell c_\ell)^{-1}$ by (3). The correction sum is finite.
In particular the uniform lower bound $|Z(v,u)|\ge\exp(-k\lambda e^B)>0$
survives in the limit. Absolute convergence of the connected sum after
removing isolated jumps also follows by increasing the cutoff domains
in its corresponding absolute integrals. Thus (2) is zero-free for
$|u|\ge M/C$ in (1), with a single-valued finite partition function
$Z(v,u)$ throughout the homotopy $0\le v\le1$.

## Fill the disk around the removable reference singularities

Take $r=M/C\le1/4$. Its entire circle satisfies $|1-u|\ge3/4\ge\eta$.
There $Z(1,u)$ has winding number zero about the origin: $Z(v,u)$ is a
continuous nonvanishing homotopy to $Z(0,u)=1$. The factor
\[
 1-K_k=\frac{-u C}{1-u C}
\]
has one zero and one pole inside the circle since $M>1$. Its winding
number is zero as well. None of the factors $s_\ell/T_\ell$ has a pole
or a zero inside the circle. By (2) the winding number of $F$ is zero.
The actual physical transform is holomorphic on $|u|<1$, so the argument
principle excludes all zeros strictly inside this circle. No individual
$K_j$ was used at its spurious poles. This completes (1). All natural
holding denominators are nonzero there: a real scale $a\in[0,1]$ can
give $1-au=0$ on the closed unit disk only at $u=1$.

The constants are deliberately sufficient and are not optimized. In (3)
the attractive part stays controlled near the first pole, but $|c_k|$
can diverge as $u\to1$. The present majorant $D$ then ceases to be
uniform. The cap omitted in (1) cannot be restored simply by setting
$\eta=0$ in this estimate.

The [exact checker](check_complemented_interval_cluster.mjs) evaluates (2)
by enumerating all correction configurations. In 324 rational real or
complex evaluations on 54 integer boards of ranks one through five it
agrees exactly with the direct backward physical recursion, including
unit-circle arguments and arguments close to $u=1$. These arithmetic
checks corroborate the algebraic identity, independently of the
sufficiency estimates in the proof.
