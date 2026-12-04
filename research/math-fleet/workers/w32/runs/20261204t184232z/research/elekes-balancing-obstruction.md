# An obstruction to balancing Elekes circle-grid blocks

Status: ordinary mathematical derivation for research review. These arguments have not been checked by Lean. This note does not claim novelty, does not settle Erdős 661, and does not exclude arbitrary balanced configurations.

Worker: research/math-fleet/w32, run 20261204t184232z.
Prepared for the root agent by /root/pr_audit, 2026-12-04.
Authorized persistence: a Git blob object only; no tree, reference, commit, or submission update.

## 1. Precise setup and source

Write
\[
  D(X,Y)=\left|\{\|x-y\|:x\in X,\ y\in Y\}\right|.
\]
We allow zero when the two sets intersect. For disjoint sets this convention makes no difference. Squaring is injective on nonnegative real numbers, so counting distances and counting squared distances are equivalent.

Fix integers \(m\ge2\) and \(s\ge m\), and put
\[
  h=ms,\qquad n=ms^2=sh.
\]
Define
\[
 P=\{(a,0):1\le a\le m\},\qquad
 Q=\{(i,\sqrt j):1\le i\le s,\quad
                 s^2+1-i^2\le j\le s^2+h-i^2\}.
\tag{1}
\]
Here \(a,i,j\) are integers. Each of the \(s\) columns has \(h\) points with positive second coordinate. Thus \(|P|=m,\ |Q|=n,\ P\cap Q=\varnothing\), and \(h\ge4\).

Primary source for (1): Surya Mathialagan, *On Bipartite Distinct Distances in the Plane*, arXiv:1912.01883v1 (4 December 2019), Section 2, equation (1), PDF page 4, Proposition 2.1:
https://arxiv.org/abs/1912.01883v1
https://arxiv.org/pdf/1912.01883v1

That proposition gives \(h\le D(P,Q)\le3h\). The integer parameterization here removes rounding questions: the paper's \(s=\sqrt{n/m}\) and its condition \(m\le n^{1/3}\) become exactly \(n=ms^2\) and \(s\ge m\). The calculations below concern what happens when attempting to balance these unequal sets.

The strongest obstruction established here is
\[
 \boxed{D(Q,Q+t)\ \ge\
 \frac{h(h-\lfloor\sqrt h\rfloor)}2\
 \ge\frac{h^2}{4}=\frac{mn}{4}
 \quad\text{for every }t\in\mathbb R^2.}
\tag{2}
\]
Consequently, the two-copy construction
\[
 A=P\cup(Q+t),\qquad B=Q\cup(P+t)
\tag{3}
\]
has a linear number of cross distances whenever it has the intended balanced cardinalities. This obstruction is independent of the coordinates of the translation.

## 2. Elementary arithmetic lemmas

### 2.1 Rational differences of square roots

If \(u,v\) are nonnegative integers and
\[
 \sqrt u-\sqrt v=q\in\mathbb Q,\qquad q\ne0,
\]
then
\[
 \sqrt u+\sqrt v=(u-v)/q\in\mathbb Q.
\]
Adding and subtracting shows that both roots are rational, hence both integers are perfect squares. The last assertion follows, for example, by writing a rational square root in lowest terms and comparing divisibility in its squared equation.

In particular, if \(u\) is not a square and \(\sqrt u-\sqrt v\) is rational, then \(u=v\). Indeed, a nonzero difference would contradict the preceding conclusion.

### 2.2 Uniqueness of signed radical differences

Let \(j,k,u,v\) be nonnegative integers. Assume \(jk\) is not a square and
\[
 \sqrt j-\sqrt k=\sqrt u-\sqrt v.
\tag{4}
\]
Then \(j=u\) and \(k=v\).

To see this, square (4):
\[
 \sqrt{jk}-\sqrt{uv}=(j+k-u-v)/2\in\mathbb Q.
\]
Since \(jk\) is not a square, Lemma 2.1 forces \(jk=uv\), and the displayed equation then gives \(j+k=u+v\). Moreover,
\[
 (\sqrt j+\sqrt k)^2=j+k+2\sqrt{jk}
                  =u+v+2\sqrt{uv}
                  =(\sqrt u+\sqrt v)^2.
\]
Both sums are nonnegative, so they are equal. Together with (4), their sum and difference give \(\sqrt j=\sqrt u\) and \(\sqrt k=\sqrt v\), hence the claimed equalities.

This lemma concerns ordered pairs and signed differences. It does not require \(j>k\). That distinction improves the factor in (2) by two compared with an argument using only positive differences.

### 2.3 Squarefree classes in an interval

Every positive integer has a unique form \(d a^2\), where \(d\) is a positive squarefree integer and \(a\) is a positive integer. Two positive integers have square product exactly when their squarefree parts coincide.

In any interval of \(h\) consecutive positive integers, each squarefree class has at most
\[
 r=\lfloor\sqrt h\rfloor
\tag{5}
\]
members. In fact, if the class has \(c\) members, list their positive square-root factors in increasing order, with least factor \(a\ge1\). The largest factor is at least \(a+c-1\). Thus the difference between the largest and smallest integers in the class is at least
\[
 d((a+c-1)^2-a^2)\ \ge\ (c-1)(c+1)=c^2-1.
\]
The entire interval has span \(h-1\), so \(c^2\le h\), proving (5).

This also proves that such an interval contains at most \(r\) perfect squares, since the squares are the class \(d=1\).

For an interval \(I\) of \(h\) consecutive positive integers, let its class sizes be \(c_d\). Then
\[
 \sum_d c_d=h,\qquad c_d\le r.
\]
The number of ordered pairs \((j,k)\in I^2\) whose product is a square is exactly \(\sum_d c_d^2\), including all diagonal pairs. Hence the number \(G\) with nonsquare product satisfies
\[
 G=h^2-\sum_d c_d^2
   \ \ge\ h^2-r\sum_d c_d
   =h(h-r).
\tag{6}
\]
For \(h\ge4\), \(r\le\sqrt h\le h/2\), so \(G\ge h^2/2\).

A small exact-integer diagnostic checked the squarefree partitions of \(\{1,\ldots,h\}\) for every \(4\le h\le400\), finding no counterexample to (5) or (6). The proof above, rather than that diagnostic, justifies the assertions.

## 3. Any translated large block creates many distances

Let \(t=(u,v)\in\mathbb R^2\). In the final column \(i=s\), the allowable \(j\)'s in (1) are exactly \(1,\ldots,h\). For each ordered pair \((j,k)\) from that interval with nonsquare product, put
\[
 \delta_{j,k}=\sqrt j-\sqrt k.
\]
By Lemma 2.2 these \(G\) real numbers are all distinct.

Take the corresponding pair of points
\[
 q_j=(s,\sqrt j)\in Q,\qquad
 q_k+t=(s+u,\sqrt k+v)\in Q+t.
\]
Their squared distance is
\[
 \|q_j-(q_k+t)\|^2=u^2+(\delta_{j,k}-v)^2.
\tag{7}
\]
For fixed \(u,v\), the real function
\[
 f(\delta)=u^2+(\delta-v)^2
\]
has fibers of size at most two. Indeed, \(f(\delta)=f(\epsilon)\) implies
\[
 (\delta-\epsilon)(\delta+\epsilon-2v)=0,
\]
so \(\epsilon=\delta\) or \(\epsilon=2v-\delta\).

It follows that (7) has at least \(G/2\) distinct values. Applying (6) proves (2). No rationality, genericity, or nonintersection hypothesis on \(t\) was used. In particular, overlap between \(Q\) and \(Q+t\) cannot invalidate this lower bound.

### Consequence for two-copy balancing

Let \(S=P\cup Q\), and choose any
\[
 t\notin S-S=\{x-y:x,y\in S\}.
\]
The excluded set is finite. This makes \(S\) and \(S+t\) disjoint, so the four pieces \(P,Q,P+t,Q+t\) are pairwise disjoint. Therefore the sets in (3) are disjoint and each has cardinality
\[
 N=n+m.
\]

Their cross-distance palette contains the distances between \(Q+t\) and \(Q\). Hence
\[
 D(A,B)\ge \frac{mn}{4}.
\]
Since \(m\ge2\) and \(m\le n\), we have
\[
 \frac{mn}{4}\ge\frac n2\ge\frac N4.
\tag{8}
\]
Thus, for any sequence of these balanced constructions with \(N\to\infty\),
\[
 \frac{D(A,B)}{N/\sqrt{\log N}}
 \ \ge\frac{\sqrt{\log N}}4\longrightarrow\infty.
\]
The natural role-swapped translation method fails even to preserve an \(O(N/\sqrt{\log N})\) distance count.

The genericity restriction was used only to give the exact cardinality and disjointness required by the target problem. The distance obstruction (2) itself holds for every real translation.

## 4. Rational points off the axis see a linear palette

Let \(z=(a,b)\) have rational coordinates and \(b\ne0\). If
\[
 \|z-(i,\sqrt j)\|^2=\|z-(u,\sqrt k)\|^2,
\]
then expanding gives
\[
 2b(\sqrt j-\sqrt k)
   =(i-a)^2-(u-a)^2+j-k.
\tag{9}
\]
The right side is rational. Since \(b\) is nonzero and rational, the root difference is rational. If \(j\) is nonsquare, Lemma 2.1 forces \(j=k\). Equation (9) then reduces to
\[
 (i-a)^2=(u-a)^2.
\]
For a fixed \(i\), there are at most two possible integer values of \(u\), namely \(i\) and \(2a-i\) when the latter is an integer. Therefore each distance from \(z\) is attained by at most two points of \(Q\) whose radicand is nonsquare.

Every column of \(Q\) contains at least \(h-r\) nonsquare radicands, by Lemma 2.3. Consequently,
\[
 \boxed{
 D(\{z\},Q)\ge\frac{s(h-r)}2\ge\frac n4
 \quad(a,b\in\mathbb Q,\ b\ne0).}
\tag{10}
\]

### Consequence for rational-center completion

Suppose \(A\subseteq\mathbb Q^2\) has \(|A|=n\), while the other color remains \(Q\).

If \(A\) contains a point off the original horizontal axis, (10) gives \(D(A,Q)\ge n/4\). If \(A\) lies entirely on that axis, fix any point of \(Q\). Each circle centered there meets the axis in at most two points, giving \(D(A,Q)\ge n/2\). Hence in all cases
\[
 D(A,Q)\ge n/4.
\tag{11}
\]
This applies in particular to attempts to pad the small set \(P\) to size \(n\) using rational points. No disjointness assumption was needed for the lower bound; it also applies to completions that satisfy disjointness.

## 5. Rational affine images and a bounded-block consequence

### 5.1 Three rational noncollinear points in \(Q\)

The final column contains \((s,1)\) and \((s,2)\), because \(h\ge4\). We claim the preceding column contains a rational point.

For each integer \(M\ge4\), the interval \([M,2M-1]\) contains an integer square. If \(M\) is a square this is immediate. Otherwise let \(k=\lfloor\sqrt M\rfloor\ge2\). Then
\[
 M\le(k+1)^2\le2k^2+1\le2M-1,
\]
where the middle inequality follows from \(k^2\ge2k\).

Apply this with \(M=2s\). The permitted radicands in column \(s-1\) run from \(2s\) to \(2s+h-1\), and \(h\ge2s\). Therefore they contain \([2s,4s-1]\), and hence a square \(k^2\). The point \((s-1,k)\in Q\), together with \((s,1)\) and \((s,2)\), gives three rational noncollinear points.

### 5.2 An affine image against the original block

Let \(T(x)=Mx+b\), with \(M\) an invertible \(2\times2\) rational matrix and \(b\in\mathbb Q^2\). The images of the three points above are rational and noncollinear, so at least one lies off the original horizontal axis. Applying (10) to that point yields
\[
 D(Q,TQ)\ge n/4.
\tag{12}
\]
This is an assertion about an untransformed \(Q\) against its rational affine image. It does not use affine invariance of Euclidean distances, which would be false.

### 5.3 Many blocks placed by rational similarities

The following limited extension is useful. Take \(k\) blocks \((P_i,Q_i)\) of the form (1), with respective sizes \(m_i,n_i\), and place them using invertible rational Euclidean similarities \(S_i\). By a rational similarity we mean an affine map with rational coefficients whose linear part satisfies \(M_i^\mathsf{T}M_i=\lambda_i^2 I\) for some \(\lambda_i>0\). Its inverse also has rational coefficients, and it preserves the number of distinct Euclidean distances.

For each block, assign the small piece \(S_iP_i\) to one color and the large piece \(S_iQ_i\) to the other. Assume all these pieces are pairwise disjoint and the final color classes have equal cardinality \(N\).

Since \(n_i>m_i\), balance requires blocks of both orientations. Choose a block \(j\) of maximum \(n_j\) and a block \(i\) whose large piece lies in the opposite color. Apply \(S_j^{-1}\). The opposite large piece still contains three rational noncollinear points, so at least one is off the axis of \(Q_j\). By (10),
\[
 D(S_jQ_j,S_iQ_i)\ge n_j/4.
\]
Also,
\[
 2N=\sum_{i=1}^k(m_i+n_i)\le2\sum_{i=1}^k n_i,
\]
so \(n_j\ge N/k\). Therefore
\[
 \boxed{D(A,B)\ge N/(4k).}
\tag{13}
\]
In particular, a fixed number of such blocks cannot give the desired little-o construction. If \(k=k(N)\) varies, (13) shows that
\[
 D(A,B)=o(N/\sqrt{\log N})
 \quad\Longrightarrow\quad
 k(N)/\sqrt{\log N}\longrightarrow\infty.
\]
This is only a necessary condition.

The similarity condition is essential to this proof: applying a general affine map to both sides does not preserve Euclidean distance cardinality. Equation (12) by itself does not justify such an extension to arbitrarily affine-transformed pairs.

## 6. Scope and next use

The calculations rigorously obstruct:

- balancing by two role-swapped copies with any translation;
- padding the original small axis set using rational points while keeping the large block fixed;
- placing the large block against a rational affine image of itself;
- bounded unions of oppositely oriented blocks positioned by rational Euclidean similarities.

They do not rule out arbitrary irrational added points, arbitrary rotations with irrational coefficients, growing families of blocks satisfying the necessary condition above, nonlinear transformations, or constructions unrelated to these circle-grid sets. No assertion is made that these elementary obstructions are new in the literature.

For formalization, the ordered radical-difference lemma in Section 2.2, the squarefree-class count (6), and the at-most-two-fibers identity after (7) are the clean reusable pieces. An independently constructed Lean candidate for the radical lemma is stored in tharunekam/math-work blob `470bec6280f9e1601a16ce8fafaa4ad9334abc73`, declaration `Fleet661.nat_sqrt_sub_injective_of_not_isSquare_mul`. Its source supplies all proof terms but has not yet been compiled. This note supplies no Lean checker receipt.

Research consequence: the appealing unequal-size \(O(\sqrt{mn})\) palette does not survive the simplest balancing operations. The cross distances between the two large pieces are already too numerous, and their obstruction is quantitative.
