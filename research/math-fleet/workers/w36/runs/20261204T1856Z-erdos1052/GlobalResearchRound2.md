# Erdős 1052: valued supplier cuts and the remaining global obstruction

Date: 2026-12-04. Worker: w36. Author: fleet_audit subagent.

**Status:** ordinary mathematical research notes, with complete derivations of the identities and obstructions stated below. These notes do not prove finiteness of unitary perfect numbers, do not complete a catalog target, and make no novelty claim. The exact root remains `Erdos1052.erdos_1052`. The graph identities below have not been formalized in Lean in this file.

## 1. What the checked infrastructure does and does not give

Write a unitary perfect number as

\[
n=2^a\prod_{p\in P}p^{e_p},\qquad a\ge1,
\]

where \(P\) is its finite set of odd prime factors, \(e_p\ge1\), and \(Q_p=p^{e_p}\). Set \(S=2^a+1\). The exact product formula is

\[
S\prod_{p\in P}(Q_p+1)=2^{a+1}\prod_{p\in P}Q_p. \tag{1}
\]

Our checked local files independently establish the prime-power representation and several consequences. They are supporting infrastructure, and many are already present in accepted reductions. In particular:

- fixed positive numerator/denominator data determine at most one finite set of simple odd primes;
- repeated odd components have total abundance less than \(4/3\);
- the binary valuation budget bounds the number of odd components in terms of \(a\);
- fixed component count gives finiteness, but the count bound depends on \(a\).

None of these bounds controls \(a\) or the repeated odd part uniformly. `BinaryChainBoundary.lean` further proves that (1), oddness, positivity, and distinctness alone permit every binary exponent: its chain \(\{2^{j+1}+1:0\le j<a\}\) satisfies the balance. It fails the necessary prime-power compatibility because both 3 and 9 occur for \(a\ge3\). Consequently a global proof must use the distinct prime bases and their exact valuation capacities.

## 2. Exact valued cut identity

For odd primes \(p,r\in P\), define

\[
\nu_{p,r}=v_p(Q_r+1),\qquad s_p=v_p(S),\qquad b_r=v_2(Q_r+1).
\]

Equation (1) gives

\[
e_p=s_p+\sum_{r\in P}\nu_{p,r},\qquad
\sum_{r\in P}b_r=a+1. \tag{2}
\]

Every odd prime factor of every numerator in (1) belongs to \(P\). Also \(\nu_{p,p}=0\), because \(p\nmid p^{e_p}+1\). These facts are essential; a graph built using only selected valuation columns would not suffice.

For a nonempty subset \(T\subseteq P\), define the abundance, binary charge, external incoming product, and odd outgoing product by

\[
\begin{aligned}
A_T&=\prod_{p\in T}\left(1+Q_p^{-1}\right),&
b_T&=\sum_{p\in T}b_p,\\
I_T&=\prod_{p\in T}p^{s_p+\sum_{r\notin T}\nu_{p,r}},&
O_T&=\prod_{r\notin T}r^{\sum_{p\in T}\nu_{r,p}}.
\end{aligned}
\]

All products here are finite. To derive the cut identity, put

\[
C_T=\prod_{p\in T}p^{\sum_{r\in T}\nu_{p,r}}.
\]

By (2), \(\prod_{p\in T}Q_p=C_TI_T\). Factoring the successors of the components inside \(T\), and using closure of all odd numerator factors inside \(P\), gives
\(\prod_{p\in T}(Q_p+1)=2^{b_T}C_TO_T\). Dividing these two positive identities yields

\[
\boxed{A_T=\frac{2^{b_T}O_T}{I_T}.} \tag{3}
\]

The full odd abundance equals \(2/(1+2^{-a})<2\). Since all its factors exceed one, every nonempty subproduct satisfies \(1<A_T<2\). Thus

\[
2^{b_T-1}O_T<I_T<2^{b_T}O_T. \tag{4}
\]

If every component in \(T\) is repeated, our established abundance bound strengthens the left inequality to

\[
\frac34\,2^{b_T}O_T<I_T<2^{b_T}O_T. \tag{5}
\]

These are exact constraints on complete valued cuts. They do not bound any of \(I_T,O_T,b_T\) separately.

### Seed reachability and a warning about the integer gap

Draw an edge from donor \(r\) to recipient \(p\) when \(\nu_{p,r}>0\), and a seed edge to \(p\) when \(s_p>0\). Each edge retains its positive valuation weight. Every nonempty \(T\) receives an edge from outside itself: otherwise \(I_T=1\), whereas (4), \(b_T\ge1\), and \(O_T\ge1\) imply \(I_T>1\). The set of vertices not reachable from the seed would have no external incoming edge. Therefore all odd vertices are seed-reachable.

The positive integer

\[
D_T=2^{b_T}O_T-I_T=(A_T-1)I_T
\]

satisfies \(D_T\ge1\). If \(A_T-1\le\varepsilon\), this yields \(I_T\ge1/\varepsilon\). It is a **lower** bound. Treating a repeated core of abundance close to one as forcing a small incoming integer reverses the inequality.

## 3. A bounded graph defect for each fixed repeated part

Let

\[
c=\prod_{p\in P,\ e_p\ge2}p^{e_p},\qquad
\Delta(c)=\sum_{e_p\ge2}(e_p-1)=\Omega(c)-\omega(c).
\]

Let \(d_p\) be the number of distinct suppliers of \(p\), counting the seed as one supplier if present. All positive edge weights are integers, so (2) implies \(1\le d_p\le e_p\). Write

\[
J=\sum_{p\in P}(d_p-1),\qquad
W=\sum_{\text{all edges }E}(\operatorname{weight}(E)-1).
\]

There are \(|P|+J\) edges. The total edge weight is \(\sum_pe_p\). Consequently

\[
\boxed{J+W=\sum_p(e_p-1)=\Delta(c).} \tag{6}
\]

The graph has \(|P|+1\) vertices including the seed and is connected after forgetting directions, by seed reachability. If opposite directed edges become parallel undirected edges, its undirected cycle rank is exactly \(J\). Thus (6) is also an exact budget for cycles plus valuation multiplicities. No bound on the number of simple branches or the magnitude of labels follows.

If an entire recipient component \(Q_p\) comes from a single odd donor \(Q_r+1\), then \(Q_p\mid Q_r+1\). The quotient is even, because \(Q_p\) is odd and \(Q_r+1\) is even. Hence
\(Q_r\ge2Q_p-1>Q_p\). A cycle in which every target's entire component is supplied by its predecessor is impossible. Splitting a repeated prime's valuation between different suppliers is precisely what breaks this full-component descent.

For \(c=p^2\), (6) leaves exactly two patterns:

1. \(J=0,W=1\): every prime has one supplier, with one valuation-two edge into \(p\); the undirected supplier graph is a tree.
2. \(J=1,W=0\): every edge has weight one, and \(p\) has two suppliers; the undirected graph has one cycle.

This is a useful finite exceptional structure, but labels on the simple chains remain unbounded. It is a candidate parameter for research, not a completed fixed-core finiteness proof.

## 4. Why the repeated-core abundance ceiling cannot bound smooth-support mass

Supplier-chain estimates that drop valuation capacities often admit arbitrary integers supported on a repeated-prime set \(T\). Summing their reciprocal weights introduces

\[
E(T)=\prod_{p\in T}(1-1/p)^{-1},
\]

whereas the repeated-core abundance is bounded using

\[
A(T)=\prod_{p\in T}(1+1/p^2).
\]

These quantities cannot control one another uniformly. More precisely, for every integer \(P\ge3\) and every real \(K>0\), there is a finite set \(T\) of primes at least \(P\) such that

\[
E(T)>K,\qquad A(T)<\frac{P}{P-1}. \tag{7}
\]

Here is a complete elementary derivation. For each integer \(m\ge2\),

\[
1+\frac1{m^2}<\frac{m^2}{m^2-1}.
\]

For any nonempty finite \(T\) with maximum \(M\), insert the omitted factors, all greater than one, and telescope:

\[
A(T)\le\prod_{m=P}^{M}\left(1+\frac1{m^2}\right)
<\prod_{m=P}^{M}\frac{m^2}{m^2-1}
=\frac{PM}{(P-1)(M+1)}<\frac P{P-1}.
\]

On the other hand, the finite Euler product over primes at most \(X\) expands as the reciprocal sum over positive integers supported on those primes. It includes every integer at most \(X\), so

\[
\prod_{p\le X}(1-1/p)^{-1}\ge\sum_{m=1}^{\lfloor X\rfloor}\frac1m.
\]

The right side is unbounded (grouping integers in successive dyadic intervals suffices). Removing the fixed finite product for primes below \(P\) leaves unbounded products over primes at least \(P\). Choose \(X\) large enough and take \(T=\{p:P\le p\le X\}\). This proves (7).

In particular the repeated abundance can be arbitrarily close to one while the first-reciprocal Euler mass is arbitrarily large. These \(T\) are abstract prime sets, **not** asserted supports of unitary perfect numbers. The conclusion is that abundance alone cannot eliminate this obstruction; additional exact support and valuation constraints are necessary.

The same issue appears concretely in the accepted `R1.H2.R1` source: its `smooth_bound` controls products over smooth integers by a product over exceptional primes involving denominators \(z-c-|N|\). The later admissibility condition contains \((z+1)/(z-2-|N|)\), and explicitly leaves small/dense kernels and a residue family open. Replacing that product by the convergent square-reciprocal product without a new argument is invalid.

## 5. Existing reductions and what remains open in them

The following references are to the read local catalog snapshot at commit `63f27075cfded77d0dadcdac59b3e8782c48f667`; the links pin that commit. Descriptions concern exact hypotheses in the Lean sources, not claims that each hypothesis has independently been solved.

| Source | Relevant content | Missing result |
|---|---|---|
| [R2](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R2.lean) | Fixed data determine the simple-prime completion. `H1` asks to bound the repeated odd core when there are at least four simple odd primes. | `H2` still asks, for every fixed odd powerful core, for finiteness of the possible binary exponents. Fixed-pair uniqueness supplies neither bound. |
| [R9](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R9.lean) | A small-component abundance cluster and a repeated-prime Euler ceiling isolate a simple small prime. | A uniform bound on the binary exponent remains a core hypothesis. |
| [R15](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R15.lean) | Stronger abundance estimates away from 3 and 5, with simple-prime multiplicity and residue conditions. | Its branches still assume uniform binary bounds. |
| [R16](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R16.lean) | Repeated-core ceiling `5200/3969` and simple-prime lower bounds, conditional on its `H1` ceiling package. | `H2` and `H3` remain uniform-exponent assertions. Improving our `4/3` constant would reproduce this type of separation. |
| [R1.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean) | Proved sparse-exception extension of Graham's argument, including `two_adic_le_nine_of_sparse_nonsimple`. | Small/dense repeated-prime kernels and the stated modulo-three residue family remain open. |
| [R1.H2.R5](https://github.com/lefttosolve2/open-math-agents/blob/63f27075cfded77d0dadcdac59b3e8782c48f667/reductions/Erdos1052.erdos_1052.R1.H2.R5.lean) | Smallest odd prime is Mersenne if simple, giving two located bottom cases. | Both resulting uniform-exponent cores remain hypotheses. |

The primary squarefree-odd-part theorem is Graham's classification into 6, 60 and 87360. His proof uses unique suppliers, geometrically growing chains viewed from Mersenne terminals, and additional small-prime residue analysis. Repeated valuations remove uniqueness. This is the relevant model for a capacity-sensitive extension, not a theorem already covering repeated cores. Source: S. W. Graham, [*Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322](https://www.fq.math.ca/Scanned/27-4/graham.pdf), especially Sections 2–4.

## 6. A concrete direction: the one-squared-prime residue family

The strongest focused direction identified here is to combine the two patterns in Section 3 with the exceptional modulo-three family in `R1.H2.R1`, retaining the exact capacities on every supplier cut.

There is a useful finite small-prime reduction for this direction. Suppose \(c=p^2\), \(p\ge10000\), and \(a\ge10\). Applying the accepted sparse-exception theorem with \(N=\{p\}\) forces

\[
4\mid a,\qquad p\equiv2\pmod3,\qquad p\mid 2^a+1,\qquad 3\mid n. \tag{8}
\]

Indeed the singleton is admissible, and its only exceptional exponent is even, so the theorem's odd-exponent witness is impossible unless all antecedents of the residue implication hold. Here \(3\) is simple, since \(p\ne3\). Neither the seed nor \(p^2+1\) is divisible by 3, by (8). The valuation-one capacity at 3 therefore gives exactly one simple prime \(q\mid n\) with

\[
q\equiv2\pmod3,\qquad v_3(q+1)=1. \tag{9}
\]

Moreover \(q<10000\). If instead \(q\ge10000\), the pair \(N=\{p,q\}\) would also be admissible: its product is at most

\[
\left(\frac{10001}{9996}\right)^2<\frac{2101}{2097},
\]

with exact positive difference `21112391/23281363728`. Since \(q\equiv2\pmod3\) and its exponent is odd, it supplies the sparse-exception theorem's witness for any residue antecedents, forcing \(a\le9\), a contradiction. The bound is deliberately coarse. It is an ordinary consequence of the existing theorem, not an independently verified Lean theorem in this note.

Thus this remaining large-\(p\) case has one small exceptional simple prime \(q<10000\), one repeated square, and one of the two exact supplier patterns. The successor \(q+1\) cannot be divisible by \(p\); all its odd factors are below \(q\) and have valuation-one capacities. This provides a finite set of concrete bottom configurations without bounding the labels above them.

**Falsifiable next subgoal:** for each feasible bottom configuration (9) and each of the two defect-one patterns, build a rational upper bound on the abundance of all compatible simple supplier chains which uses exact incoming capacities and is uniform in their unbounded labels. It must either exclude the configuration for sufficiently large \(p,a\), or expose an explicit admissible family on which the proposed bound fails. No strict bound is currently established. A coarse estimate permitting reuse of a prime's valuation-one capacity is unacceptable.

Even success for this family would leave higher repeated exponents, multiple repeated primes, and small repeated primes. It would be substantive restricted progress; it would not finish the root. This direction is recommended because it directly targets an identified open residue mechanism instead of re-proving product formulas or fixed-parameter finiteness.

## 7. Guardrails for further attempts

- Primitive-divisor arguments that only force a number of distinct divisors of an exponent do not bound the exponent. Prime exponent subsequences and sparse divisor patterns remain possible.
- A finite reciprocal sum, a thin candidate-prime set, or a finite list of graph states does not by itself imply finitely many binary exponents.
- An edge into a repeated prime need not supply its entire prime power. Descent of full components cannot be applied to such a partial edge.
- An integer cut gap gives the lower bound explained after (5), not a size cap.
- A uniform first-reciprocal saving of order \(1/p^2\) must be proved for complete capacity-respecting subgraphs; it does not follow from the repeated factor's own abundance.

Ford's primary paper on prime sets closed under divisors of \(p-1\) develops a sieve and transfer-matrix contraction when a prime is omitted. It is a methodological analogy only: our successors are \(p+1\) and \(p^e+1\), and their valuation budgets differ. Its thinness theorem does not imply finiteness here. Source: Kevin Ford, [*Sieving Very Thin Sets of Primes, and Pratt Trees with Missing Primes*](https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf), Theorem 1 and Sections 3–4.

## 8. Review and provenance records

Independent source reviews completed in this round:

| File | SHA256 | Outcome |
|---|---|---|
| `SimplePrimeUniqueness.lean` | `1064f4844cf5a2b0dfe51fe7729e37fafcf7908844c63d2232724cfa4298806c` | Mathematical review and independent pinned-toolchain build passed. |
| `UnitaryDivisors.lean` | `10957093b1a089b93479de598ca38884db750ccee4063f6ef7e827c3859a44c2` | Full component extension reviewed and independently rebuilt. |
| `BinaryChainBoundary.lean` | `581f4ee43b05288fb5fbb6cf7ae19a1df9e456e9dd5d58256000b0c37b30e74c` | Independent build with warnings as errors passed; all 12 axiom reports contain only standard axioms. |

The matching `.review.json` files retain exact commands and clean stdout. These reviews do not change the root's unresolved status.
