# The strict odd crossings at one half

Let \(R_m=\varphi(m)/m\) for squarefree \(m\), let \(F\) denote the Euler-product distribution with selection probabilities \(1/p\), and set
\[
 {\cal O}=\{m\ {\rm odd\ squarefree}:\ R_m<1/2<R_{m/P^+(m)}\}.
\]
This excludes the exact label \(2\) and all crossings obtained after the ratio has already equalled one half. For \(P>5\) put
\[
 S_{\rm odd}(P)=\sum_{\substack{m\in{\cal O}\\P^+(m)>P}}\frac1m,\qquad
 S_3(P)=\sum_{\substack{m\in{\cal O}\\3\mid m,\ P^+(m)>P}}\frac1m .
\]
If \({\cal A}_{3/4}\) is the divisor-minimal crossing antichain at \(3/4\), then \(m\mapsto3m\) gives an exact bijection from its labels with largest prime above \(P\) onto the labels defining \(S_3(P)\). In fact \(m/P^+(m)\) has ratio above \(3/4\) and cannot contain 2 or 3. Multiplying the two strict crossing inequalities by \(2/3\) gives the forward map, and division by 3 gives its inverse. Thus
\[
 S_3(P)=\frac13\sum_{\substack{m\in{\cal A}_{3/4}\\P^+(m)>P}}\frac1m .
\]

The right-slope proof in [A first-crossing criterion for the two one-sided slopes](primitive-first-crossing-slopes.md) applies to \({\cal O}\) at \(1/2\). Indeed all upper-side residual tests are strict at their lower endpoint. An equality at their upper endpoint would require a squarefree label \(mp\) with \(R_{mp}=1/2\). Distinct squarefree labels have distinct Euler ratios, so this can occur only at \(p=2\). For every later \(p\) the exact largest-prime identity holds for the strict crossings. A strict crossing above 2 has odd support, since any prefix containing 2 has ratio at most \(1/2\). The proof by geometric tests and its converse therefore apply to the entire tail with no change in constants. In particular
\[
 \begin{aligned}
 F'_+(1/2)=d_+&\quad\Longleftrightarrow\quad
             P S_{\rm odd}(P)\longrightarrow \tfrac14 e^\gamma d_+,\\
 F'_+(3/4)=d_+&\quad\Longleftrightarrow\quad
             P S_3(P)\longrightarrow \tfrac3{16} e^\gamma d_+ ,
 \end{aligned}
\]
for every finite \(d_+\ge0\). Both formulas concern actual full-law right slopes. For example an \(o(1/P)\) estimate on all strict odd crossings at half would force the right slope to vanish at both named points. The attained left-side cusp at \(1/2\) plays no role in either assertion.

The unconditional upper-side separation \(R_v-1/2\ge1/(2v)\) for odd positive prefixes supplies the same divisor estimate for these strict crossings as in [A local Hölder bound from rational separation of Euler ratios](euler-approximation-local-holder.md). When the largest prime lies in \([Y,2Y]\), \(m\ge Y\) and all proper ordered prefixes are strictly above one half. The dense-divisor step thus needs no gap condition for an exactly attained even label. It gives \(S_{\rm odd}(P)\ll\sqrt{\log P/(P\log\log P)}\). In particular one may truncate \(S_{\rm odd}(P)\) and \(S_3(P)\) at largest prime \(P^{2+\epsilon}\) with error \(o(1/P)\) for every fixed \(\epsilon>0\). Neither this unconditional upper bound nor a fixed-rank enumeration evaluates the required limit.