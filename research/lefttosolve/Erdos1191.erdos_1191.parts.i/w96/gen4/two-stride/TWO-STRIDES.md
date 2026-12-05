# Two arithmetic progressions in an infinite Sidon set

Let \(P(u,q,H)=\{u+qi:0\le i<H\}\), where \(u\) is an integer and \(q,H\) are positive integers. A Sidon set has unique unordered pair sums, with doubles included. Equivalently, each positive integer occurs at most once as a difference of two marks.

For \(\theta\ge0\), define \(M_\theta(A,H)\) to be the supremum of \((m_1^2+m_2^2)/H\) over two disjoint progressions \(P_i=P(u_i,q_i,H)\) with \(1\le q_i\le H^\theta\), where \(m_i=|A\cap P_i|\). Define
\[
 C_\theta=\sup_{\substack{A\subseteq\mathbb N\\ A\ {\rm infinite\ Sidon}}}
                  \limsup_{H\to\infty} M_\theta(A,H).
\]
Then
\[
 C_\theta=\begin{cases}1&0\le\theta<1/2,\\2&\theta\ge1/2.\end{cases}
\]
The same answer holds when the first progression has step one. It also holds when the step bound is imposed only on \(\max(q_1,q_2)/\gcd(q_1,q_2)\). In all three formulations a single infinite set realizes the relevant lower bounds along prime-square lengths.

## Upper bound with the actual steps

Put \(Q=\operatorname{lcm}(q_1,q_2)\), \(t_i=Q/q_i\), and \(D=\max(t_1,t_2)=\max(q_1,q_2)/\gcd(q_1,q_2)\). For every integer \(h\ge1\),
\[
 \sum_{i=1}^2\frac{m_i^2}{H+t_i(h-1)}
 \ \le\ 1-\frac1h+\frac{m_1+m_2}{h}.                                      \tag{1}
\]
This inequality requires only that the two sets of selected marks be disjoint. The progressions themselves may intersect if the common positions carry no selected marks.

For \(s\) marks \(B\) in an integer interval of length \(w\), let \(c_j\) count the marks in \([j,j+h-1]\), over all integer \(j\). Then \(\sum c_j=hs\), at most \(w+h-1\) terms are nonzero, and
\[
 \sum_jc_j^2=hs+2\sum_{a<b\in B}(h-b+a)_+ .
\]
Cauchy–Schwarz bounds the last doubled pair sum from below by \(h^2s^2/(w+h-1)-hs\). This is the classical short-difference argument for finite Sidon sets. [Riblet, §3](https://arxiv.org/pdf/2202.01296)

For each progression, let \(E_i\subseteq[0,H)\) be its set of marked indices. Count all representations \(z=e+t_i j\) with \(e\in E_i\) and \(0\le j<h\). The total count is \(hm_i\) and the support has length at most \(H+t_i(h-1)\). An off-diagonal coincidence with shift-index difference \(k>0\) comes from two marked indices differing by \(t_i k\), hence two physical marks differing by \(Qk\). Each such pair contributes \(h-k\) coincidences in each order. Across both progressions, at most one pair can represent each \(Qk\). Cauchy–Schwarz for the two representation counts separately, followed by \(2\sum_{k=1}^{h-1}(h-k)=h(h-1)\), gives (1).

Each \(m_i\le 1+\sqrt{2H}\), since its \(\binom{m_i}{2}\) positive index differences are distinct and less than \(H\). Equation (1) gives
\[
 \frac{m_1^2+m_2^2}{H}\le
 (1+Dh/H)\left(1+\frac{m_1+m_2}{h}\right).
\]
If \(D=o(\sqrt H)\), take \(h=\lceil H^{3/4}/\sqrt D\rceil\). Both error terms tend to zero. In particular, for \(D\le H^\theta,\ \theta<1/2\), the error is \(O(H^{-(1-2\theta)/4})\), uniformly in the translations and the choice of the Sidon set. For arbitrary steps, treating each progression on its own and taking \(h=\lceil H^{3/4}\rceil\) proves \(m_i^2/H\le1+O(H^{-1/4})\). This gives the universal upper bound two.

## The transition at the prime squares

For an odd prime \(p\), choose a primitive root \(g\) modulo \(p\). Ruzsa's construction consists of the \(p-1\) representatives in \([0,p(p-1))\) given by
\[
 b_i\equiv i\pmod{p-1},\qquad b_i\equiv g^i\pmod p,\qquad 0\le i<p-1 .
\]
The Chinese remainder theorem gives one representative per index. The residues \(b_i\bmod p\) are exactly the nonzero field elements. A sum of two representatives determines both the sum of their field labels modulo \(p\) and their product \(g^{i+j}\) via the residue modulo \(p-1\). The two labels are the roots, with multiplicity, of the resulting monic quadratic. This proves the Sidon property and the injectivity of reduction modulo \(p\). [Ruzsa, 1993](https://doi.org/10.4064/aa-65-3-259-282) · [O’Bryant, reference 59](https://arxiv.org/pdf/math/0407117)

Write \(B\) for this set and \(H=p^2\). Every positive difference of \(pB\) is divisible by \(p\). No positive difference of \(B\) is divisible by \(p\). Consequently \(B\) and an adequately separated translate of \(pB\) form one Sidon set. Concretely take an integer offset \(c>2(p+1)H\). All differences between the two blocks exceed both internal diameters. Two equal cross differences would give a common internal difference unless their endpoints agree. These two blocks lie in disjoint \(H\)-term progressions of steps \(1,p\), with \(p-1\) marks each. Here \(p=\sqrt H\) exactly. The ordinary block alone already supplies the lower bound one when the second progression must have a smaller step.

## A single infinite witness

Given a finite Sidon prefix \(F\) and one of the two-block finite sets \(G\) above, delete from \(G\) the larger endpoint of each pair whose difference is a positive difference of \(F\). The set \(G\) is Sidon, so at most \(|\Delta^+F|\le\binom{|F|}{2}\) marks are deleted in total. The surviving positive differences are disjoint from those of \(F\). Translate the surviving set until all new marks exceed all old marks and every cross difference exceeds both internal diameters. The same difference argument makes the union Sidon. The translation preserves the steps and lengths of the two test progressions. This finite-deletion and separation argument is classical. [Halberstam–Roth method in O’Bryant, Lemma 9](https://arxiv.org/html/2606.28651v3#S4)

Start with the empty set and choose successively larger primes \(p_j> j(1+\binom{|F|}{2})\) at stage \(j\), increasing the global translation at every stage. Both new blocks retain at least \(p_j-1-\binom{|F|}{2}=(1-o(1))p_j\) marks. Their increasing union is Sidon because every putative repeated difference lies in some finite stage. Along \(H_j=p_j^2\), it has \(M_\theta(A,H_j)\ge2-o(1)\) for \(\theta\ge1/2\). For any \(\theta\ge0\), use its ordinary block with a second disjoint ordinary progression to obtain \(M_\theta(A,H_j)\ge1-o(1)\). This proves both extremal values.

## Relation to earlier work

Riblet studies the number of Sidon marks in a union of integer intervals. His translated-window count is used above. The present statistic retains the two squared occupancies separately and permits different steps. The distinction matters even for equal lengths because different divisions of a fixed total between the two progressions have different sums of squares. [Riblet](https://doi.org/10.1007/s10474-022-01246-x)

Ortega and Prendiville prove equidistribution of near-extremal finite rulers in intervals and residue classes inside their original ambient interval. Cintioli studies the positions and gaps of one dense ruler, and credits Bado's earlier finite gap bounds. Their hypotheses concern one ambient interval, whereas the extremum here ranges over two independently translated progressions. A targeted literature search on December 5, 2026 found these related results. Priority for the exact two-progression formulation remains unverified. [Ortega–Prendiville](https://doi.org/10.5802/jtnb.1239) · [Cintioli](https://arxiv.org/html/2612.00687v2)

The canonical proof of Erdős 329 already formalizes Ruzsa's construction and the growing-block method. Its archived proof credits @ldy985, and the merged version by @Vigants gives an especially short proof using the CRT filter. The accompanying Lean source exposes the injectivity and missing-residue facts which that theorem keeps inside its proof, and uses W96's affine extension criterion to form the two different strides. The Lean module includes the finite prime endpoint and the finite deletion-and-translation step. Pinned kernel verification is pending. The upper bound and infinite extremum are proved in this note. This note is a research result about the local statistic \(C_\theta\). The universal critical-liminf question in Erdős 1191 remains open. [Canonical proof, historical source](https://github.com/lefttosolve2/open-math-agents/blob/4ae1a026a5c28a35b8acfa3b59ac7403c6f5b116/proofs/Erdos329.erdos_329.variants.kruckeberg_1961.lean) · [Erdős 1191](https://www.erdosproblems.com/1191)

