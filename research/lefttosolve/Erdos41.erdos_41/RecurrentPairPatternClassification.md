# Repeated configurations in a pair sumset

Let \(A\subseteq\mathbb Z\) be a \(B_3\) set, with repeated summands permitted. For a nonempty set of offsets \(S\), write
\[
{\cal O}_A(S)=\{t\in\mathbb Z:t+S\subseteq 2A\},\qquad D=A-A.
\]
If \((S-S)\cap D\) contains a nonzero element, then \({\cal O}_A(S)\) is empty, a singleton, or an exact translate of \(A\). More precisely, if the pattern has two distinct occurrences, there is a unique \(c\) such that
\[
 S\subseteq c+A,\qquad {\cal O}_A(S)=A-c.
\]
Neither \(S\) nor \(A\) needs to be finite. Consequently an additive rectangle \(S+T\subseteq2A\), with at least two distinct elements in each factor, is contained in \((A+c)+(A-c)\) as a rectangle with these exact two factors whenever one factor has a nonzero gap in \(D\). If the gap initially belongs to \(T-T\), interchange the two factors. Consequently if \(|S|,|{\cal O}_A(S)|\ge2\), there are only two possibilities. A site gap on either side gives the canonical picture above. In the other case both \(S\) and its entire occurrence set have all nonzero differences outside \(D\), so each adds injectively to \(A\).

The two-offset shared-site identity also appears in the October 2026 finite pair-spectrum calculation of [grandchallenge/MATH-PROGRAMME](https://github.com/grandchallenge/MATH-PROGRAMME/blob/cc02c29/research/erdos-41-density/SHADOW_CORRELATION_SPECTRUM.md). The classification below applies this identity twice to the full pattern and its occurrence set.

**Proof.** Every nonzero \(d\in D\) determines a unique ordered site pair \(f,e\) with \(e-f=d\), by the \(B_2\) property. For \(p,q\in2A\) with \(q-p=e-f\), represent \(p=x+y,\ q=u+v\). The triple equality \(x+y+e=u+v+f\) puts \(f\) among \(x,y\), since \(f\ne e\). Removing it gives the same remaining site \(z\) on the two sides, so \(p=f+z,\ q=e+z\).

Choose \(s_0,s_1\in S\) with \(s_1-s_0=e-f\), and set \(c=s_0-f\). For every \(t\in{\cal O}_A(S)\), the preceding identity gives \(t+c\in A\). If \(t\ne t'\) are two occurrences, apply the same identity to \(p=t+s,\ q=t'+s\) and to the two distinct sites \(t+c,t'+c\). It gives \(s-c\in A\) for every \(s\in S\). Conversely \(t+c\in A\) and \(S-c\subseteq A\) imply \(t+S\subseteq2A\). Uniqueness of \(c\) follows from uniqueness of the ordered pair realizing \(s_1-s_0\).

**Limits of integer translates.** Suppose \(t_j\) are distinct integers and the sets \(2A-t_j\) converge on each finite interval to \(P\subseteq\mathbb Z\). If \(P\) contains two sites with a nonzero gap in \(D\), then it equals \(c+A\), and \(t_j+c\in A\) for every sufficiently large \(j\). If \(P\) has no such gap, the map \(A\times P\to\mathbb Z\) given by addition is injective. For the first assertion fix the witnessing two offsets in \(P\) and their constant \(c\). Each additional \(s\in P\) eventually occurs together with these offsets, so \(s-c\in A\). Conversely \(c+A\) belongs to \(2A-t_j\) once \(t_j+c\in A\). The second assertion is the equality criterion for a direct sum. In particular every sequence of distinct sites \(a_j\in A\) satisfies \(2A-a_j\to A\) on finite intervals: for \(s\notin A\), at most one \(a\in A\) satisfies \(s+a\in2A\), by the shared-site identity.

Let \(M_A(W)=\sup_u |A\cap[u,u+W]|\). Let \(m\) be the maximum number of pair labels in an integral width-\(W\) window that occurs arbitrarily far to the right. A finite pigeonhole argument on the possible offset sets now gives, for every \(H\) with \(A\cap[0,H]\ne\varnothing\),
\[
 m\le\max\!\left(M_A(W),\left\lfloor{W+H+1\over |A\cap[0,H]|}\right\rfloor\right).
\]
Indeed in the direct case we can add the recurrent profile injectively to all the sites in \([0,H]\); in the translated-site case it already has at most \(M_A(W)\) sites. Triple-sum uniqueness gives \(M_A(W)(M_A(W)+1)(M_A(W)+2)/6\le3W+1\). If \(A\) is a natural row with one-based \(a_n\le D n^3\), choosing \(H=\lfloor W/2\rfloor\) gives the recurrent-window bound
\[
 \limsup_{W\to\infty}\limsup_{t\to\infty}{|\,2A\cap[t,t+W]\,|\over W^{2/3}}
 \ \le\ {3\over2}\,2^{1/3}\,D^{1/3}.
\]
The order of limits allows recurrence of a fixed integer profile before increasing its width.


**All windows and their complexity.** There are at most
\[
 (W+1)\sum_{\substack{1\le d\le W\\d\in D}}(W-d+1)
\]
exceptional physical integers \(t\) at width \(W\). For every other \(t\), the complete word \(U=(2A-t)\cap[0,W]\) is either exactly \((c+A)\cap[0,W]\) for some \(c\), or addition \(A\times U\to\mathbb Z\) is injective. To count exceptions, an old gap at relative sites \(s,s+d\) fixes \(c=s-f_d\). It forces \(t+c\in A\), hence includes the entire expected translate in the window. An extra offset \(v\) has \(v-c\notin A\), and at most one \(a=t+c\) can have \(a+(v-c)\in2A\). Two such anchors would force \(v-c\in A\) by the shared-site identity. Sum over \(d,s,v\). In particular the exceptional count is \(O(W^3)\), uniformly for every \(B_3\) row. The nonempty translated-site words with two or more points have at most \(O(W^2)\) shapes since any two positions fix their underlying old site pair and then the translation.

Here is a bound on the number \(p_{2A}(W)\) of *all* distinct width-\(W\) binary words of the pair sumset. Fix \(H\) and put \(n=|A\cap[0,H]|\), \(L=W+H+1\). In the graph on \([0,W]\) joining vertices separated by a nonzero difference from \(A\cap[0,H]\), any \(u\)-point set induces average degree at least \(u n^2/L-n\). Indeed, count ordered collisions in the addition of this set to the \(n\) anchors. Cauchy–Schwarz gives at least \(u^2n^2/L\) coincidences, including \(un\) diagonal ones; uniqueness of each nonzero anchor difference identifies each off-diagonal coincidence with one oriented edge. Thus, until a candidate vertex set reaches size \((1+\delta)L/n\), its maximum degree is at least \(\rho\) times its size, where \(\rho=\delta n^2/((1+\delta)L)\). A fixed deterministic maximum-degree ordering encodes each independent set by the selected vertices encountered before this cutoff, and its remaining subset at the cutoff. Skip and delete the current maximum-degree vertex if unselected; when it is selected record it and delete its entire closed neighborhood. Each recording shrinks the available set by a factor at most \(1-\rho\), so there are at most \(1+\log(W+1)/\rho\) recorded vertices. The unordered recorded set and fixed ordering reconstruct the process. The terminal vertex set has size at most \((1+\delta)L/n\).

Under the one-based cubic cap \(a_i\le Di^3\), choose \(H=\lfloor W/2\rfloor\), \(\delta=W^{-1/12}\). The recorded subsets then contribute \(O_D(W^{5/12}\log^2 W)=o(W^{2/3})\) to the logarithm of the number of words. The translated-site words and all transient exceptions contribute only polynomially many additional words. In natural logarithms this gives
\[
 \limsup_{W\to\infty}{\log p_{2A}(W)\over W^{2/3}}
 \le (\log 2)\,{3\over2}\,2^{1/3}D^{1/3}.
\]
The graph bound also works with any translated anchor interval of diameter \(H\). No global cap is needed in the finite counting argument.

**Higher orders.** Write \(\Sigma U\) for the sum of a finite multiset of sites and use \(0A=\{0\}\). Fix a \(B_h\) row \(A\), an integer \(1\le m\le h\), a nonempty pattern \(S\), and let \(O=\{t:t+S\subseteq mA\}\). Suppose \(O\subseteq c+kA\), where \(k\ge0,\ m+k\le h\). For one occurrence \(t_0\in O\), write \(t_0=c+\Sigma W\) with \(|W|=k\), and represent \(t_0+s=\Sigma U_s\) with \(|U_s|=m\). With the coordinatewise multiset intersection
\[
 I=W\cap\bigcap_{s\in S}U_s,\qquad d=|I|,
\]
the full translation set is exactly \(O=t_0-\Sigma I+dA\). For any \(t=c+\Sigma W'\in O\), equality of sums of \(U_s'+W\) and \(U_s+W'\) and the \(B_h\) property imply equality of these multisets; lower orders follow by padding with a common site. The signed multiplicity vector \(W'-W\) can therefore remove sites only from \(I\), so \(J=I+W'-W\) is a nonnegative multiset of size \(d\). It gives \(t=t_0-\Sigma I+\Sigma J\). Conversely replacing \(I\) by any such \(J\) in every \(U_s\) gives an occurrence. The argument works for infinite \(S\) because \(I\) is bounded by the finite multiset \(W\).

In particular for any \(B_{2m}\) row every nonempty pattern inside \(mA\) has empty occurrence set or one translate of \(dA\) for some \(0\le d\le m\). Take an offset \(s_*\in S\) and \(c=-s_*,k=m\). Its tuple is already among the \(U_s\). For \(B_3,m=2\), one old gap is precisely what supplies the sharper \(k=1\) hypothesis. Under these exact-rigidity hypotheses a finite number \(>1\) of occurrences is impossible when \(A\) is infinite.

For every \(B_{m+1}\) row, the same cancellation also gives a uniform relation between successive sumsets:
\[
 \#\{a\in A:x+a\in mA\}=
 \begin{cases}
 |A|,&x\in(m-1)A,\\
 0\ \text{or}\ 1,&x\notin(m-1)A.
 \end{cases}
\]
Indeed for two distinct anchors the length-\((m+1)\) comparison forces the two length-\(m\) tuples to contain their respective anchors, leaving a common length-\((m-1)\) representation of \(x\). In particular for every finite nonempty \(F\subseteq A\) the average \(|F|^{-1}\sum_{a\in F}1_{mA}(x+a)\) equals one on \((m-1)A\) and is at most \(1/|F|\) everywhere else. Applying the same averaging principle successively recovers each \(1_{(m-j)A}\) uniformly from \(1_{mA}\) with error at most \(\sum_{i=1}^j1/|F_i|\), for arbitrary finite site samples \(F_i\). Conversely for a \(B_m\) row the displayed off-site cap already implies \(B_{m+1}\). A nontrivial equality at order \(m+1\) has disjoint supports after the \(B_m\) cancellation test. Remove one different site from each side to find \(x\) with two anchors. If \(x\in(m-1)A\), adjoining the removed site to a representation of \(x\) and using \(B_m\) makes the two original tuples share a site, a contradiction.

The core natural-coordinate source is `RecurrentPairPatterns.lean`. It quantifies over arbitrary predicates of offsets. `verify_recurrent_pair_patterns.mjs` directly enumerates 8,056 patterns with a site gap on four finite \(B_3\) sets and 1,890 higher-order cases in \(2A\) and \(3A\); 17 of the first patterns have two or more occurrences. The enumeration checks all their occurrences. The unrestricted normalized counting theorem remains open.
