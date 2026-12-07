# A two-count Markov process for every saturated matching residual

Consider an $m$-by-$i$ matrix with $1\le i\le m$, and let $C$ be its minimum full column matching cost. The independent-spacing result gives $mC\overset d=G+D$, where $G$ is an independent shape-$i$ rate-one Gamma variable. The [edge-word argument](saturated-spacing-residual.md) establishes the positive-spacing construction directly for $i<m$. The [decreasing-rate queue derivation](square-shape-residual.md) supplies the same formula for $i=m$ without using a zero-rate spacing. Only differences of the ordered points enter the residual.

In operational time start with $S=i$ original particles and $Q=0$ pending particles, each with an independent rate-one exponential clock. Each pending particle targets one currently surviving original; multiple particles may target the same original. An original death deletes all pending particles targeting that original. The departing original then creates a new pending particle with probability $(S-1)/m$, choosing a uniformly random target from the remaining $S-1$ originals. The complementary outcome creates none. A pending clock ringing simply deletes that pending particle. The reward rate is $mQ/(m-S)$, interpreted as zero at $Q=0$. The total accumulated reward has exactly the law of $D$.

Indeed, the time change $dv=(1-s/m)\,dt$ turns each residual spacing, originally of rate $s(1-s/m)$ in spacing time $t$, into an operational spacing of rate $s$. These are exactly the departures of independent unit-rate originals. At a departure with $s$ originals remaining, a fresh pending particle is activated with probability $s/m$. Given activation, choose a parent uniformly from those $s$ originals, and take an independent unit-rate operational clock. Conditional on the original paths, the chance this particle is still pending a spacing time $t$ after its creation is
$$
 \frac{s}{m}\cdot\frac{s_r(t)}s\cdot
  \exp\!\left(-\int_0^t(1-s_r(v)/m)\,dv\right).
$$
This equals the spacings survival function, with value zero when $s=0$. Choices and clocks for distinct departing originals are independent conditional on the original paths. Their total spacing-time duration becomes the reward integral in operational time. When $i=m$ the original first waiting time has no pending particles and contributes zero, so its choice has no effect.

Conditional on the count history, pending parents are independent uniform marks on the surviving originals. This follows inductively since clocks select their ringing particle uniformly within its type and have no parent-dependent rate. When an original dies, conditional on the number or identities of the pending particles whose parent survived, their marks remain independent uniform marks on the smaller set. A new child receives an independent uniform mark. Thus the pair $(S,Q)$ is Markov. In particular each original departure thins $Q$ pending particles independently with survival probability $(S-1)/S$ and then adds an independent Bernoulli arrival of parameter $(S-1)/m$.

## Transform and Newton form

Let $R_{s,q}$ be the remaining-reward transform at parameter $u$ in state $(s,q)$, and set $R_{0,0}=1$. For $s\ge1$, let $B\sim\mathrm{Binomial}(q,(s-1)/s)$ and $J\sim\mathrm{Bernoulli}((s-1)/m)$ independently. Conditioning on the first exponential event gives
$$
 \left(s+q-u\frac{m q}{m-s}\right)R_{s,q}
      = q R_{s,q-1}+s\,\mathbb E R_{s-1,B+J}.
$$
The first term is omitted for $q=0$, and so is its zero reward in the holding factor. Reachable states satisfy $q\le i-s\le m-s$, hence $m q/(m-s)\le s+q$, which gives nonsingular divisors throughout $\Re u<1$. The original transform is $(1-u)^{-i}R_{i,0}$. These equations include simultaneous losses of arbitrarily many pending particles.

Write $R_{s,q}=\sum_{h=0}^{i-s} c_{s,h}(q)_{\underline h}$ on the grid $0\le q\le i-s$. With $b=(s-1)/m$ and $v=m/(m-s)$, the next row satisfies
$$
 (s+h-u v h)c_{s,h}
 =u v c_{s,h-1}+s((s-1)/s)^h\,[c_{s-1,h}+b(h+1)c_{s-1,h+1}].
$$
The first term vanishes when $h=0$, including the initial $s=m$ row where $v$ is undefined. For $s=1$ one can set $c_{0,0}=1$ and all other $c_{0,h}=0$; the thinned population is then always empty. This follows from $q\nabla(q)_{\underline h}=h(q)_{\underline h}$, multiplication by $q$, binomial thinning of factorial moments, and the unit-shift identity for $(q+1)_{\underline h}$. Terms of degree greater than $i-s$ vanish on the grid. The scalar answer is $c_{i,0}$.

The [rational comparison](check_residual_chain.py) verifies 235 three-way identities between the original ghost recurrence, the pending-parent recurrence and its Newton form, including squares through size 12. This gives a separate finite model for the unresolved balanced case. The presence of nonnegative transition probabilities controls its poles; a proof that the resulting numerator stays nonzero in the required disk remains open.
