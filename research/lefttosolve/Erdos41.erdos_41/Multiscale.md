# A dimension obstruction for nested finite-field moment curves

The cubic moment curve gives large finite sets with unique triple sums in a three-dimensional vector space over a finite field of characteristic greater than three. Could one retain its critical density at every scale by using a nested sequence of finite-field parameter spaces and a single choice of digits? The following obstruction applies even when each successive parameter space adds just one basis vector and all three output coordinates can be mixed linearly before selecting digits.

## Field growth in a flag

Let `F` be a finite field of size `q` and characteristic greater than three. Let `L/F` be algebraic and let

\[
 1\in W_1\subset W_2\subset\cdots\subset L,\qquad \dim_F W_n=n.
\]

Write \(S_n=\operatorname{span}_F\{uv:u,v\in W_n\}\) and \(T_n=\operatorname{span}_F\{uvw:u,v,w\in W_n\}\). Infinitely many indices \(n\) satisfy

\[
 \dim S_n\ge 2n-2,\qquad \dim T_n\ge 2n-2.
\]

Indeed, \(K_n=F(W_n)\) is a finite field extension for each \(n\). The chain of these fields changes infinitely often, since otherwise every \(W_n\) would lie in a single finite-dimensional space. At a change choose \(x\in W_n\setminus K_{n-1}\). Since \(1\in W_n\), the two spaces \(W_{n-1}\) and \(xW_{n-1}\) belong to \(S_n\). They intersect only in zero, since \(xv=u\) for \(v\ne0\) and \(u,v\in K_{n-1}\) would imply \(x=u/v\in K_{n-1}\). Multiplication by \(x\) is injective. This proves the bound for \(S_n\), and \(S_n\subseteq T_n\) gives the other bound.

## The joint three-coordinate bound

Write \(M_n=\{(u,u^2,u^3):u\in W_n\}\). Then

\[
 \operatorname{span}_F M_n=W_n\oplus S_n\oplus T_n\quad\text{inside }L^3.
\]

For each fixed \(u\), take the three points with parameters \(u,2u,3u\). The matrix of coefficients on the three coordinate vectors has rows \((j,j^2,j^3)\), \(j=1,2,3\). Its determinant is \(12\), which is invertible in the stated characteristic. Hence the linear span contains \((u,0,0),(0,u^2,0),(0,0,u^3)\) separately. The identity \(2uv=(u+v)^2-u^2-v^2\) shows that the square coordinates span \(S_n\). For the cubic coordinates use

\[
6uvw=(u+v+w)^3-(u+v)^3-(u+w)^3-(v+w)^3+u^3+v^3+w^3.
\]

The reverse inclusion follows from the definitions. Thus at every change of field

\[
 \boxed{\dim_F \operatorname{span}_F M_n\ge 5n-4.}
\]

This bound applies after every injective linear transformation of the joint ambient space. For context, the finite moment-curve sets have the \(B_3\) property in the additive group of \(L^3\): equality of three moment-vector sums equates the first three power sums, which determine the three elementary symmetric functions by Newton's identities. The triples are therefore roots, with multiplicity, of the same monic cubic.

## Consequence for fixed-digit embeddings

Suppose an injective \(F\)-linear map sends the span of the union of these curves into the space of finitely supported digit vectors over \(F\). Use a fixed bijection \(F\to\{0,\ldots,q-1\}\) that sends zero to zero and interpret the resulting digit string as an ordinary base-\(q\) integer, with position zero least significant. If every encoded point of \(M_n\) had value less than \(q^m\), the **entire span** of its digit vectors would lie in the first \(m\) coordinates. At a change of field the maximum encoded value \(X_n\) must therefore satisfy

\[
 X_n\ge q^{5n-5}.
\]

If the layers are ordered so that all parameters outside \(W_n\) encode to integers larger than \(X_n\), the positive counting function at \(X_n\) is at most \(q^n\). The quotient by \(X_n^{1/3}\) is then at most \(q^{(5-2n)/3}\) along infinitely many \(n\), proving zero lower limit for this construction. Without the ordering assumption the dimension bound still rules out fitting **every entire prefix** into \([0,Cq^{3n}]\) for any fixed \(C\). Points from later layers might populate the gaps. The argument makes no assumption that the integer-digit map preserves triple sums through carries, and the dimension conclusion holds independently of that issue.

This identifies the specific difficulty with a nested cubic-moment construction. The registered Erdős theorem quantifies over all infinite integer \(B_3\) sets, most of which have no such given representation. Neither this argument nor the finite calculation below proves its full statement.

## Reproducible finite example

Take \(F=\mathbb F_5\), \(L=F[\alpha]/(\alpha^4-3)\). To verify the quotient is a field, first adjoin \(b\) with \(b^2=3\), a nonsquare in \(F\). Its norm in \(\mathbb F_{25}/F\) is \(-3=2\), also a nonsquare in \(F\). A square has square norm, so \(b\) is a nonsquare in \(\mathbb F_{25}\). Adjoining its square root \(\alpha\) consequently has degree four over \(F\). Use the flag in the order \(1,\alpha^2,\alpha,\alpha^3\). Direct Gaussian elimination on the actual moment vectors gives the following dimensions.

| Parameter dimension | Number of points | Joint moment span dimension |
| --- | --- | --- |
| 1 | 5 | 3 |
| 2 | 25 | 6 |
| 3 | 125 | 11 |
| 4 | 625 | 12 |

The change at dimension three attains \(5n-4=11\). This is a finite arithmetic check of that example.

```python
from itertools import product

p = 5

def mul(a, b):
    c = [0] * 7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for k in range(6, 3, -1):
        c[k-4] += 3*c[k]
    return tuple(x % p for x in c[:4])

def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                inv = pow(v[j], -1, p)
                basis[j] = [(x*inv) % p for x in v]
                break
            c = v[j]
            v = [(x-c*y) % p for x, y in zip(v, basis[j])]
    return len(basis)

order = (0, 2, 1, 3)
for n in range(1, 5):
    points = []
    for digits in product(range(p), repeat=n):
        x = [0]*4
        for j, d in zip(order, digits):
            x[j] = d
        x = tuple(x)
        square = mul(x, x)
        points.append(x + square + mul(square, x))
    print(n, len(points), rank(points))
```

## Three translated difference sets for an arbitrary integer B₃ set

Unlike the field obstruction above, the following identity applies to every integer \(B_3\) set. Let \(D=\{b-a:a,b\in A,\ a<b\}\). Each positive difference has a unique defining pair: equating two differences gives a two-term sum identity, which can be padded with a common element to obtain a three-term identity. Fix edges \(a<b\) and \(c<d\) in \(A\). Define

\[
 T=\{x\in D:x+(b-a)\in D,\ x+(d-c)\in D\}.
\]

The following union is exact. Include a row only when its stated condition holds.

| Condition | Contribution to \(T\) |
| --- | --- |
| \(b=d\) | \(\{v-b:v\in A,\ v>b\}\) |
| \(a=c\) | \(\{a-u:u\in A,\ u<a\}\) |
| \(b<c\) | \(\{c-b\}\) |
| \(d<a\) | \(\{a-d\}\) |

The endpoint-concatenation identity is the published *Triangle fact*, Claim 1 of Section 3.1 in Girão, Illingworth, Powierski, Savery, Scott, Tamitegama and Tan, *Induced subgraphs of induced subgraphs of large chromatic number*. Their Claim 2 also reconstructs a complete chain from its consecutive partial sums up to reversal. The four cases above re-express the triangle identity as an exact correlation formula. [Paper, Section 3.1](https://people.maths.ox.ac.uk/savery/Papers/inducedinduced.pdf)

In detail, two positive edge lengths add to an element of \(D\) precisely when their edges concatenate head to tail. If \((b-a)+(d-c)=v-u\) with \(u<v\), then \(b+d+u=a+c+v\). Triple uniqueness gives equality of the two three-element multisets. If neither \(b=c\) nor \(d=a\), strict increase forces \(b=v=d\). Membership of \(a\) in the left multiset then forces \(a=u\), after which the original equality forces \(d=c\), a contradiction. In either permitted case the concatenated interval supplies the converse. Applying the identity to \(x=v-u\) with each fixed edge produces the four rows, and each row supplies its own witness.

In particular, when the four endpoints are distinct there is **exactly one** simultaneous upward translate for strictly separated intervals and **none** for overlapping or nested intervals. Without requiring the two shifts to be upward, the graph on \(D\) joining distinct labels \(h,k\) when \(h+k\in D\) or \(|h-k|\in D\) is the line graph of the complete graph on \(A\). Indeed, applying the concatenation identity to a sum, or to the smaller edge and the difference, recovers incidence; intervals sharing an endpoint supply the third edge between their other endpoints. Thus two nonincident labels have exactly four common neighbors in the undirected graph, one joining each possible pair of their endpoints. Also \(2h\notin D\) for every \(h\in D\) because an increasing edge cannot concatenate with itself.

The signed arithmetic profile records a discrete constraint even at arbitrarily large scales. Turning it into a zero-liminf proof would require showing that critical lower growth forces a forbidden simultaneous translate. No such recurrence assertion follows just from the identities proved here.

`Multiscale.lean` states the exact set-membership equivalence directly for `Erdos41.NtupleCondition A 3`. This independent exhaustive check validates all four cases on 1,098 qualifying subsets of `{0,…,17}` of sizes three through seven and all 8,622 unordered pairs of their distinct positive differences.

```python
from itertools import combinations, combinations_with_replacement

families = pairs_checked = 0
for size in range(3, 8):
    for a in combinations(range(18), size):
        sums = [sum(t) for t in combinations_with_replacement(a, 3)]
        if len(sums) != len(set(sums)):
            continue
        families += 1
        edge = {v-u:(u,v) for u,v in combinations(a, 2)}
        D = set(edge)
        assert all(2*d not in D for d in D)
        for d, e in combinations(D, 2):
            p,q = edge[d]
            r,s = edge[e]
            actual = {x for x in D if x+d in D and x+e in D}
            candidates = set()
            if q == s:
                candidates.update(v-q for v in a if q < v)
            if p == r:
                candidates.update(p-u for u in a if u < p)
            if q < r:
                candidates.add(r-q)
            if s < p:
                candidates.add(p-s)
            assert actual == candidates
            pairs_checked += 1
print(families, pairs_checked)
```

## A reciprocal-gap estimate across logarithmic scales

Suppose an infinite \(B_3\) set is a counterexample. For some \(c,C>0\) and every sufficiently large integer \(X\), its positive counting function satisfies \(cX^{1/3}\le A(X)\le CX^{1/3}\). The upper estimate follows by injecting all unordered triples with repetitions from the positive prefix into \([3,3X]\). Choose an integer \(B\ge2\) large enough that \(cB^{1/3}>2C\). Write \(T_k=B^k\), let \(S_k=A\cap[T_k,BT_k)\), and let \(G_k\) be the greatest number of consecutive integers in \([T_k,3BT_k]\) all missing from \(A\), taking zero when needed. Then \(|S_k|\ge c_0 T_k^{1/3}\) for all sufficiently large \(k\), for some constant \(c_0>0\).

For all sufficiently large integers \(L\),

\[
 \sum_{L<k\le 3L/2}
    \frac{B^{2k/3}}{G_k+1} \le C_0
\]

for a constant independent of \(L\). In particular, for \(0<\eta\le1\), at most \(\tfrac32 C_0\eta L\) indices in this band have \(G_k+1\le\eta k B^{2k/3}\). For any desired fraction less than one, a sufficiently small fixed \(\eta\) forces a gap at least this large at that fraction of the scale indices in **every sufficiently large band**. This supplies more information on the frequency of the gaps than a divergent subsequence of maximum gaps.

**Proof.** Set \(H=B^L\). For each \(k\) in the indicated band and each pair \(a\le b\) in \(S_k\), consider all \(v\in A\cap[a+b-H,a+b+H]\). All these \(v\) exceed \(b\), since \(a\ge T_k>H\). The map \((a,b,v)\mapsto a+b-v\) is injective across the entire family. An equality gives multisets \(\{a,b,v'\}=\{a',b',v\}\). Because \(v>a,b\), it follows that \(v=v'\), and the ordering recovers \(a,b\). Distinct shells give disjoint pairs. All images are among the \(2H+1\) integers in \([-H,H]\).

The pair's interval lies in \([T_k,3BT_k]\). If it contains \(s\) points of \(A\), splitting the other integers at these points gives \(2H+1\le s+(s+1)G_k\), hence \(s\ge(2H+2)/(G_k+1)-1\). Write \(P_k=|S_k|(|S_k|+1)/2\). Summing the last bound and applying the common image budget gives

\[
 (2H+2)\sum_k \frac{P_k}{G_k+1}\le 2H+1+\sum_k P_k.
\]

The prefix estimates give \(c_1T_k^{2/3}\le P_k\le C_1T_k^{2/3}\). The geometric sum of the upper bounds is \(O(B^{L})=O(H)\), proving the estimate. Each index satisfying \(G_k+1\le\eta kT_k^{2/3}\) contributes at least \(1/(\eta k)\ge 2/(3\eta L)\), which gives the asserted count.

There is a corresponding statement about the **locations** of the gaps. For this location statement fix \(0<\delta<1/4\), choose a scale uniformly from the smaller band \((1+\delta)L\le k\le(3/2-\delta)L\), and then an unordered pair with repetition uniformly from that scale. If \(s\) is the number of \(A\)-points within \(H\) of the pair sum, the same injection gives

\[
 \mathbb E\left[\frac{T_k^{2/3}}{H}s\right]
 \le \frac{2H+1}{c_1H\,\#\{k\}}=O(1/L).
\]

For at least half of all scales, at least half of their pairs consequently have \(s\le K H/(LT_k^{2/3})\) for a fixed large enough \(K\). For these pairs, one of the empty runs **inside their own window** has length at least \((2H+1-s)/(s+1)\gg LT_k^{2/3}\). Here \(LT_k^{2/3}=o(H)\) uniformly in the band. Many pairs can lead to the same gap. The argument supplies no lower bound on the number of distinct gaps within one shell.

The published problem-day note describes an obstruction based on the maximum consecutive gap along a subsequence. The band estimate above follows from the displayed finite packing inequality; a hypothetical set may still have sufficiently large gaps on these scales. [Prior gap argument](https://erdosproblemaday.com/day/41-b3-density)

## Quantitative oscillation on multiplicative windows

Put \(f(X)=A(X)/X^{1/3}\) on positive integers. Take positive integers \(H,J\) and put \(\alpha=\min_{H\le X\le 17\cdot8^JH} f(X)>0\) and \(\beta=\max_{H\le X\le 17\cdot8^JH} f(X)\). The following finite alternative holds:

\[
 \frac\beta\alpha-1>\frac1{51\cdot8^J}
 \qquad\text{or}\qquad
 J\,\alpha^3\le 24\cdot17^{2/3}(2+H^{-1}).
\]

To prove it, assume \(\rho=\beta/\alpha-1\le 1/(51\cdot8^J)\). At each of the \(J\) disjoint scales \(T=8^jH\), \(1\le j\le J\), the interval \((T,8T]\) has at least \((2\alpha-\beta)T^{1/3}\ge\alpha T^{1/3}/2\) elements of \(A\), hence at least \(\alpha^2T^{2/3}/8\) unordered pairs with repetition. Write \(s=a+b\) for a pair sum. The number of elements in \((s-H,s+H]\) is at least

\[
 \begin{aligned}
 &\alpha\left[(s+H)^{1/3}-(s-H)^{1/3}-\rho(s-H)^{1/3}\right]\\
 &\hspace{2em}\ge \alpha\left[\frac{2H}{3(17T)^{2/3}}-\rho(17T)^{1/3}\right]
 \ge \frac{\alpha H}{3(17T)^{2/3}}.
 \end{aligned}
\]

Here \(2T<s\le16T\), so all endpoints used in the prefix comparison lie in the specified window. The cube-root derivative decreases on the positive half-line, and \(\rho\le H/(51T)\) at every chosen scale. All the resulting signed triples again inject into \([-H,H]\). Multiplication of the pair and occupancy bounds, followed by summation, gives the second alternative.

Consequently, if \(\ell=\liminf f(X)>0\) and \(J>48\cdot17^{2/3}/\ell^3\) is fixed, then **every sufficiently large** multiplicative window \([H,17\cdot 8^J H]\) has maximum-to-minimum ratio greater than \(1+1/(51\cdot 8^J)\). Indeed its minimum eventually exceeds any fixed number below \(\ell\); choose this number sufficiently close to \(\ell\) to contradict the second alternative. In particular, if \(u=\limsup f(X)\), then \(u/\ell-1\ge 1/(51\cdot8^J)\). A positive constant limit, or a critical counting function with a positive bounded slowly varying factor, cannot describe a counterexample. Oscillatory counting functions can still satisfy this necessary condition. The numerical constants are conservative and come directly from the displayed finite argument.

## What fixed-shift arithmetic retains under dilation

Fix \(h=b-a\in D\) with \(a<b\). The concatenation criterion gives the disjoint decomposition

\[
 D\cap(D-h)=\{v-b:v\in A,\ v>b\}\ \sqcup\ \{a-u:u\in A,\ u<a\}.
\]

A gap common to both pieces would be realized by two different increasing pairs, contradicting the Sidon property. Thus the number of such gaps up to \(RT\), for fixed \(R\), is \(O_R(T^{1/3})\). The natural macroscopic normalization for a difference measure counts pairs with weight \(T^{-2/3}\). At that normalization this entire fixed-shift intersection vanishes. Treating a continuum tangent of the difference set as though each of its real differences had retained a unique integer representation is therefore unjustified. Exact three-set arithmetic would require additional microscopic control as the shifts grow.

## Restrictions on singular periodic limits

Use the hypotheses and signed-convolution bound of [LogPeriodicLimits.md](LogPeriodicLimits.md), with dilation factor \(b>1\). They also impose the following restrictions on a singular tangent \(\mu\).

1. For any compact \(I\) inside a half-open fundamental shell \([u,bu)\), the restriction \(\nu=\mu|_I\) has finite critical energy \(\iint |x-y|^{-2/3}\,d\nu(x)d\nu(y)\). Indeed \(\mu([0,1])>0\) by homogeneity. Multiplying the mass of all pairs with \(|x-y|\le1\) by that positive quantity and applying the signed-triple bound on \((-2,3)\) shows that this pair mass is finite. The contributions from \(x,y\in b^kI\) are disjoint in \(x\); hence \(\sum_{k\ge1} b^{2k/3}(\nu\otimes\nu)\{|x-y|\le b^{-k}\}<\infty\). Summing the geometric kernel inside the integral proves the energy estimate. In particular an Ahlfors-regular shell measure of dimension exactly \(2/3\) is impossible: its pair mass at radius \(b^{-k}\) is bounded below by a constant multiple of \(b^{-2k/3}\).
2. The measure \(\mu\) is mutually singular with its positive pair-sum measure \(\mu*\mu\). For finite compact restrictions \(\alpha,\beta,\gamma\le\mu\), put \(Q(r)=(\alpha\otimes\beta\otimes\gamma)\{|x+y-z|<r\}\) and first restrict \(\beta\) to one fundamental shell. The signed-triple bound on \((-1,1)\), disjointness of the dilated shells for the second coordinate and the three factors of the scaling law give \(\sum_{k\ge1}b^kQ(b^{-k})\le4\). It follows that \(\iint_{|s-z|<1}|s-z|^{-1}\,d(\alpha*\beta)(s)d\gamma(z)<\infty\). If these measures both dominated some nonzero finite measure \(\lambda\), its self-energy at exponent one would be finite. This is impossible in one dimension: partition a compact interval containing positive mass into \(O(1/r)\) bins of width less than \(r\). Cauchy–Schwarz gives \((\lambda\otimes\lambda)\{|s-z|<r\}\gg r\); the geometric energy sum diverges. Countable decompositions into bounded ranges and a choice of fundamental shell give the full mutual singularity assertion. Regrouping the signed form as \(x-(z-y)\) gives the same conclusion for the pair-difference measure. These are exact-dilation versions of the pair-energy and convolution separation noted in the problem brief.
3. A nonzero tangent cannot be homogeneous under two multiplicatively independent factors. If \(b,c>1\) have irrational logarithm ratio and both dilation laws hold, continuity of dilation on compactly supported continuous test functions extends the law from \(b^m c^n\), \(m,n\in\mathbb Z\), to every positive real dilation. Consequently \(\mu([0,x])=Kx^{1/3}\) with \(K>0\), contradicting the absolute-continuity obstruction. In particular, eventual counting identities \(A(tx)=t^{1/3}A(x)+o(x^{1/3})\) for both \(t=b,c\) are incompatible with a positive cubic-root liminf. Vague subsequential limits exist by the finite cubic prefix bound; a positive liminf prevents a zero limit. The two identities transfer at the continuity points of the limit distribution function and then on all Borel sets.

The already published continuum example is exactly homogeneous under the *single* factor 1000. Its shell has 200 branches at each stage, its carrier is sum-free and it was constructed to obey the signed and positive capacity estimates. These necessary conditions do not transfer the integer uniqueness constraint to a continuum contradiction. [Original countermodel and proof](https://github.com/jeanfelixM/open-math-agents/blob/33b59ac9c14e90e6add2e5d2bb71a8be3ff74727/research/erdos-41/continuum/signed-convolution.md)

A further Fourier test applies even without periodicity. For each compactly supported finite restriction \(\nu\) of a tangent measure, the ordered positive-triple count gives \(\nu*\nu*\nu\le6\,dx\) by the same product-convergence argument as the signed count. Its density is compactly supported, in both \(L^1\) and \(L^2\). Riemann–Lebesgue and Plancherel therefore give \(\widehat\nu(t)\to0\) and \(\int|\widehat\nu(t)|^6\,dt<\infty\). This excludes non-Rajchman singular candidates. The base-1000 construction uses random perturbations precisely to obtain Fourier decay.

Finally \(D\) cannot contain a length-three **Brauer configuration** \(\{h,x,x+h,x+2h\}\), with \(h>0\). If \(h,x,x+h\in D\), the edge for \(x+h\) is the concatenation of the edges for \(x\) and \(h\). It has the same first or the same last endpoint as the edge for \(h\); its second concatenation with that edge is impossible. Therefore \(x+2h\notin D\). In particular \(D\) contains no interval of \(2h+1\) consecutive integers for any fixed \(h\in D\). A sufficient remaining additive-combinatorial statement would be that a set of integers with lower counting growth \(\gg N^{1/3}\) must have such a configuration in its positive difference set. This recurrence is unproved here. The established finite results on pair-sum spectra and off-spectrum energies in the [independent multiscale investigation](https://github.com/grandchallenge/MATH-PROGRAMME/issues/2622) give additional comparison constraints.

## Brauer configurations modulo integers and the size of their lifts

Assume there are integers \(N_j\to\infty\) and a constant \(c>0\) such that
\(P_j=A\cap[0,N_j]\) has size \(m_j\ge cN_j^{1/3}\). Write
\(D_j=\{b-a:a,b\in P_j,\ a<b\}\) and \(D=\bigcup_j D_j\), after taking the
\(N_j\) increasing. A B₃ set is B₂ by padding with a common summand and cancelling.
Consequently each positive difference has a unique ordered pair of endpoints,
and \(M_j=|D_j|=m_j(m_j-1)/2\).

**Theorem.** After passing to one subsequence there are constants \(k,\beta>0\)
and a positive integer \(Q\) with the following property. Fix any positive
\(h\in D\cap Q\mathbb Z\) and any \(q>2h\). For all sufficiently large \(j\),
at least \(k m_j^6/q^2\) ordered triples of actual positive differences
\((d_0,d_1,d_2)\in D_j^3\) satisfy
\[
 d_1-d_0\equiv d_2-d_1\equiv h\pmod q,\qquad
 |d_1-d_0-h|>\beta m_j^3,\quad |d_2-d_1-h|>\beta m_j^3.
\]
Their first terms occupy at least \(k' q\) different residue classes for some
\(k'>0\) independent of \(h,q\). Both errors are nonzero multiples of \(q\).
Since \(m_j^3\ge c^3N_j\), both errors exceed a fixed positive fraction of the
original interval length. There are arbitrarily large eligible *fixed* \(h\):
one residue class of \(A\) modulo \(Q\) is infinite. For each chosen \(h\), it
also belongs to \(D_j\) for all large \(j\). The threshold on \(j\) may depend
on \(q,h\).

**A bound on each integer shift.** For any finite \(P\subseteq A\) of size
\(m\), write \(D_P\) for its positive differences. For every nonzero integer \(t\),
\[
 |\{(d,d')\in D_P^2:d'-d=t\}|\le 3m.
\]
Write \(d=v-u\), \(d'=z-w\) using their unique endpoints. The equation becomes
\(z+u-w=t+v\). When \(w\ne u\), it also differs from \(z\), since \(w<z\).
For each of the \(m\) choices of \(v\), signed-triple injectivity determines \(w\)
and the unordered pair \(\{z,u\}\), with at most two possible orders. When
\(w=u\), the nonzero difference \(z-v=t\) uniquely determines \(z,v\) by B₂,
and there are at most \(m\) common endpoints \(w=u\). The estimate applies to
every \(t\), independently of whether \(|t|\) belongs to \(D\).

**Many residue classes carrying three populated fibers.** Use the compatible
subsequence in [ResidueGrowth.md](ResidueGrowth.md), further extracting so that
the uniform distributions on \(D_j\) also converge on every finite quotient.
Denote the latter limit on the profinite integers by \(\lambda\). If
\(\nu=\sigma*\widetilde\sigma\) is the full limiting difference distribution,
then \(\lambda\le2\nu\). Indeed the unnormalized positive oriented distribution
on ordered pairs is at most the full one, and its total mass is
\(M_j/m_j^2\to1/2\). The finite fourth-collision estimate and compatibility give
\(\nu\) an \(L^2\) Haar density. Equivalently, the compatible conditional
densities form an \(L^2\)-bounded martingale along the cofinal quotients
\(n!\). Thus \(\lambda=g\,du\) for Haar probability \(u\), where \(g\ge0\),
\(\int g=1\), and \(C=\int g^2<\infty\). In particular the closure of the
*positive* difference set has Haar measure at least \(1/C\).

Put \(g_q=\mathbb E(g\mid \mathbb Z/q\mathbb Z)\), viewed as a function on the
quotient. It has mean one and squared norm at most \(C\). Its values in
\([1/2,4C]\) account for at least \(1/4\) of its integral, so they occupy at
least \(\delta=1/(16C)\) of quotient Haar measure. Translations of \(g\) are
continuous in \(L^1\). Choose \(Q\) so that every shift in
\(Q\widehat{\mathbb Z}\) moves \(g\) by at most \(\delta/16\) in \(L^1\).
This follows, for example, by approximating \(g\) with a function on a single
finite quotient. Conditional expectation commutes with translation and
contracts the \(L^1\) norm. For a multiple \(h\) of \(Q\), both shifts \(h,2h\)
therefore move \(g_q\) by at most \(\delta/16\), **even when \(Q\nmid q\)**.
Markov's inequality excludes at most \(\delta/4\) of the residues for each
shift whose change exceeds \(1/4\). At least \(\eta q\) residues \(r\), where
\(\eta=\delta/2\), have all three \(g_q(r),g_q(r+h),g_q(r+2h)\) in
\([1/4,5C]\).

For fixed \(q,h\), convergence on the finite quotient now makes each of the
three corresponding fibers of \(D_j\) have size between \(M_j/(8q)\) and
\(U M_j/q\), where \(U=6C\), for all large \(j\). At least
\(\kappa M_j^3/q^2\) ordered triples lie above these good residues, where
\(\kappa=\eta/8^3\).

**Counting the possible integer lifts.** Drop subscripts \(j\). For each one
of the two consecutive steps, an error of absolute value at most \(L\) gives
at most \(2L/q+1\) possible integer shifts \(t=h+aq\). Every such \(t\)
is nonzero since \(0<h<q\). The integer-shift bound counts at most \(3m\)
ordered pairs for each \(t\). Restriction to the good residues permits at
most \(UM/q\) representatives for the remaining third term, including when
the second step was fixed. The total number of triples with either error
at most \(L\) is therefore bounded by
\[
 6m\frac{UM}{q}\left(\frac{2L}{q}+1\right).
\]
Set \(L=\kappa M^2/(48Um)\). The displayed upper bound is at most
\(\kappa M^3/(2q^2)\) once \(M^2/m\ge24Uq/\kappa\). At least half of the
original lower bound survives. Since \(M\ge m^2/4\) for \(m\ge2\), one may
take \(k=\kappa/128\) and \(\beta=\kappa/(768U)\). Each good initial
residue supplies at most \((UM/q)^3\) triples, giving
\(k'=\kappa/(2U^3)\).

The previously proved integer Brauer exclusion separately rules out two
simultaneously zero errors for *every* choice of integer representatives.
The lift count shows that critical density is compatible, at each fixed
modulus, only with many triples whose two errors both have macroscopic size.
This profinite proof treats each modulus separately. The finite estimate below
treats most primes of order \(\sqrt{N_j}\) by controlling their fibers directly.

As a finite example, the B₃ row \((0,4,7,27,32,93,137,212,355,500,667,864)\)
has 66 positive differences. Modulo 13 with step \(h=4\), direct enumeration
finds 1,301 ordered modular triples, 1,224 with both errors nonzero, and 729
with both absolute errors exceeding 100. Its largest multiplicity for a
nonzero integer shift is 10.

### A finite estimate for growing moduli

The integer-shift bound also gives a measure of the distribution of a single
finite row without interchanging limits. Let \(M_r=|\{d\in D_P:d\equiv r\bmod q\}|\)
for \(P\subseteq[0,N]\). Expanding the square and grouping by the exact
positive multiple of \(q\) gives
\[
 \sum_r M_r^2=M+2\sum_{1\le l\le N/q}
       |\{(d,d')\in D_P^2:d'-d=lq\}|\le M+6mN/q.
\]
In particular
\[
 |\{d\bmod q:d\in D_P\}|\ \ge\ \frac{q}{\,q/M+6mN/M^2\,}.
\]
For \(m\ge cN^{1/3}\), \(m\ge2\), and \(q\le Bm^2\), this occupies at
least a fraction \(1/(4B+96/c^3)\) of the quotient. Here \(q\) may grow
with \(N\); this estimate supplies density of the possible residues alone.

For the full difference distribution \(v_q\) in [ResidueGrowth.md](ResidueGrowth.md),
the exact quadruple multiplicity for \(a+b-c-d=0\) is \(2m^2-m\) by B₂.
For each *nonzero* integer \(t\), the multiplicity of \(a+b-c-d=t\) is at
most \(4m\). With \(d\) fixed, the uncancelled triples contributing
\(a+b-c=t+d\) have at most two orders. The cases \(c=a\) and \(c=b\) each
give at most \(m\) further quadruples in total because \(t\) has at most one
oriented B₂ difference representation. There are at most \(4N/q\) nonzero
multiples of \(q\) between \(-2N\) and \(2N\). Consequently
\[
 q\sum_{r\bmod q}v_q(r)^2
   \le \frac{16N}{m^3}+\frac{q(2m^2-m)}{m^4}.
\]
This changes the growing-modulus error term from \(O(q/m)\) to \(O(q/m^2)\).

### Arbitrary fixed steps at prime moduli

For every \(\epsilon>0\), choose a fixed finite quotient \(Q\) such that
\(\|g-g_Q\|_2<\epsilon\). When \(\gcd(q,Q)=1\), the two quotients are
independent for Haar measure by the Chinese remainder theorem, hence
\(\mathbb E(g_Q\mid\bmod q)=1\) and \(\|g_q-1\|_2<\epsilon\).
It follows that \(g_q\) tends to one in \(L^2\) along moduli whose least
prime divisor tends to infinity. In particular, for large primes \(p\),
uniformly in \(h\bmod p\), all three conditional densities at
\(r,r+h,r+2h\) lie in \([1/2,3/2]\) for a proportion \(1-o(1)\) of \(r\):
Chebyshev's bound at the three translated residues is at most
\(12\|g_p-1\|_2^2\). The finite lift argument therefore applies at all
sufficiently large primes to any preassigned \(h\in D\), including steps
outside the subgroup \(Q\mathbb Z\).

### Macroscopic lifts at growing prime moduli for a single row

There is also a uniform finite result for most moduli of order \(\sqrt N\).
Let \(Q=2\lceil\sqrt N\rceil\), and let \(P\subseteq[0,N]\) be a B₃
row with \(m\ge cN^{1/3}\). For all but an \(o_c(1)\) fraction of primes
\(Q\le p<2Q\), **every** integer step \(1\le h\le N\) with \(p\nmid h\)
has at least
\[
 \frac{m^6}{2048p^2}
\]
distinct triples of positive differences with both consecutive increments
congruent to \(h\bmod p\) and with both absolute wrap errors greater than
\(m^3/18432\). Their initial residue classes number at least \(p/108\).
When \(h\in D_P\), these are modular Brauer configurations with the specified
difference step. All bounds concern the given row for sufficiently large
\(N\) depending on \(c\).

To prove the fiber estimate, index a matrix \(B\) by the frequencies
\(\xi=a/p\), \(1\le a<p\), \(Q\le p<2Q\) prime, and integers
\(0\le n\le N\), with entries \(e^{2\pi i n\xi}\). The frequencies are
distinct and at least \(\Delta=1/(4Q^2)\) apart on the circle. A diagonal
entry of \(BB^*\) is \(N+1\). Its off-diagonal entry at separation \(s\)
has absolute value at most \(1/(2\|s\|_{\mathbb R/\mathbb Z})\), by summing
the geometric series. Counting successively farther neighbors clockwise and
counterclockwise bounds the sum of all off-diagonal absolute values in
any row by \(\Delta^{-1}(1+\log(1/\Delta))\). The operator norm of this
Hermitian Gram matrix is bounded by its largest absolute row sum. By
duality the squared operator norm of \(B\) has the same bound.

Apply this estimate to the indicator of \(D_P\), of squared norm \(M\).
Orthogonality of characters on the quotient gives
\[
 V_p:=\frac1p\sum_{r\bmod p}\left|\frac{p M_{r,p}}M-1\right|^2
 =\frac1{M^2}\sum_{a=1}^{p-1}
       \left|\sum_{d\in D_P}e^{2\pi i ad/p}\right|^2 .
\]
Thus \(\sum_p V_p\ll (N+Q^2\log(2Q))/M\). The prime number theorem gives
\(\gg Q/\log Q\) primes in the interval. Since \(M\ge m^2/4\), their
average \(V_p\) is \(O_c(N^{-1/6}\log^2(2N))=o_c(1)\).
Outside an \(o_c(1)\) fraction of primes, \(V_p=o_c(1)\); for example use
the square root of this upper bound as the Markov threshold.

For each remaining prime, all three fiber sizes at \(r,r+h,r+2h\) lie in
\([M/(2p),3M/(2p)]\) outside at most \(12V_p p\) exceptional \(r\), for
*every* \(h\bmod p\). For large \(N\), at least half of the \(p\) residues
are consequently good. The preceding finite lift count applies with
\(\kappa=1/16\), \(U=3/2\), and \(L=M^2/(1152m)\). Its condition
\(M^2/m\ge576p\) follows from \(M^2/m\ge c^3 N/16\) and \(p<2Q\).
The number of surviving triples is at least \(M^3/(32p^2)\). Each good
residue accounts for at most \(27M^3/(8p^3)\), proving both assertions.

For two distinct primes in this interval their product is greater than
\(4N\). An integer triple for the same \(h\in D_P\) cannot satisfy the
two congruences for both primes: its two integer errors have absolute values
at most \(2N\), so simultaneous divisibility forces both to vanish, which
contradicts the integer Brauer exclusion. Thus different primes really do
use disjoint sets of lifts. Summing over the good primes gives at least
a constant times \(m^6/(\sqrt N\log N)\) distinct integer triples for each
\(h\in D_P\), whose two errors share a prime of order \(\sqrt N\).

The prime count used here follows from [NIST DLMF, §27.12, Asymptotic Formulas for Primes](https://dlmf.nist.gov/27.12).

## Why a uniform sixth-moment estimate still loses inter-shell equalities

A different test sequence can have critical lower growth, exact B₃ on each sufficiently large dyadic shell, and a uniform weighted sixth-moment bound. In each shell \([2^j,2^{j+1})\), translate an integer lift of a finite Bose–Chowla B₃ set of size comparable to \(2^{j/3}\) into the shell. For example, take a power of two \(q\) with \(q^3\le2^j<8q^3\) and lift the cyclic set modulo \(q^3-1\). For the finitely many initial terms use \(1,2,4\), which explicitly violate global B₃. The preceding complete shell and the geometric sum of all shells give counting growth comparable to \(N^{1/3}\) at every large \(N\). [Bose–Chowla construction, Theorem 1 in Nathanson (2022)](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2022-198.pdf)

For arbitrary finitely supported Fourier coefficients on this set, let \(F_j\) be the trigonometric polynomial of its terms in the \(j\)th shell. Within each large shell, triple uniqueness and Cauchy–Schwarz give \(\|F_j\|_6\le6^{1/6}\|\widehat F_j\|_2\). The bounded initial portion changes only the constant. There is an elementary global bound. Write \(S_j=\sum_{i\le j}F_i\), take finitely many shells, and set \(K=\max_j\|S_j\|_6\). The polynomial
\[
 G_j=S_j^3-S_{j-1}^3=F_j(S_j^2+S_jS_{j-1}+S_{j-1}^2)
\]
has frequencies in \([2^j,6\cdot 2^j)\); we use the fact that all underlying frequencies are positive. Every frequency belongs to at most three such intervals. Parseval, the three-term Cauchy inequality on each frequency, and Hölder therefore give
\[
 \|S_l\|_6^6=\Bigl\|\sum_{j\le l}G_j\Bigr\|_2^2
 \le3\sum_{j\le l}\|G_j\|_2^2
 \le27K^4\sum_j\|F_j\|_6^2.
\]
Taking a maximizing \(l\) gives \(K\le\sqrt{27}(\sum_j\|F_j\|_6^2)^{1/2}\), including the trivial case \(K=0\). Finitely many seed terms can be placed in their ordinary dyadic shells and absorbed in the constant.
Thus the uniform weighted moment bound and shellwise uniqueness still allow the critical lower counting rate. Comparing the actual integer triple sums from different shells retains information these two properties discard.

## An exact cross-block obstruction to investigate

For a B₃ prefix \(P\) of size \(m\), define \(R(d)\) as the number of ordered quadruples \((u,v,x,y)\in P^4\) with \(u+v-x-y=d\). Pair-sum uniqueness gives \(R(0)=2m^2-m\). For \(d=b-a\ne0\) represented by \(a,b\in P\), equality of the multisets \(\{u,v,a\}=\{x,y,b\}\) forces the positive pair to be \(\{b,t\}\) and the negative pair to be \(\{a,t\}\). Counting orders separately for \(t=a,b\) gives exactly \(R(d)=4m-4\).

For a nonzero \(d\) unrepresented by a pair difference in \(P\), no positive coordinate of a solution equals a negative coordinate. Hold \(u\) fixed and compare two solutions. The equality \(v+x'+y'=v'+x+y\) forces \(v=v'\) because \(v\ne x,y\), and then the two negative pairs agree as multisets. Thus \(R(d)\le2m\). For \(m\ge3\), the nonzero values with \(R(d)>2m\) are precisely the nonzero members of \(P-P\).

Finally, the difference of two distinct later terms \(c,c'\notin P\) must satisfy \(R(c-c')=0\): a representation by a quadruple would equate two triples from \(A\) having different unique terms outside \(P\). Any attempt to extend a bounded-deadline prefix therefore has to fit all future differences into the zero set of its four-term correlation. The unresolved implication is whether a cubic lower counting rate forces some future difference into its positive set.
