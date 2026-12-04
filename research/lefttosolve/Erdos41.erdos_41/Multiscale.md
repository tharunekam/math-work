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
