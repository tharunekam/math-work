# Independent audit of the joint-classification induction

## Verdict and exact scope

**Conditional pass.** The infinite induction in the reviewed version is mathematically sound under its stated all-shift overlap-freeness and finite rank hypotheses. I found no blocking error in the vector descent, the windows at `k = 0`, the degree estimates, the common-period argument, the recurrence propagation, or the removal of the alternating term. In particular, the last duplicate relation produced by propagation, with shift `j = s - 1`, is supported on all of the original rows, including the final row.

Reviewed source:

- Path: `/tmp/shallit-8d35-structure/joint-classification.md`
- SHA256: `2eb920bf04518fc59aeee72261dfbc8077b8cfc1d4ad15004d2f723bf95f1170`
- Source length: 72 lines.
- Audit date: 2026-12-02.

This is an independent mathematical audit of the infinite argument. I did not run the original finite base replay, the automaton computation, Walnut, a Hankel search, or a Lean verifier. I did not inspect or modify the other reviewers' mathematical notes. The source was read only; this review was written in the assigned review directory. No external service was used.

The accepted conclusion is the following conditional auxiliary theorem. For the fixed point of

\[
1\mapsto12,\quad 2\mapsto23,\quad 3\mapsto14,\quad 4\mapsto32,
\]

let \(v(t)=e_{a(t)}\), and let column \(j\) of \(M(k,L,d)\) be
\((v(k+j),\ldots,v(k+L-1+j))\). Subject to the finite hypotheses below,

\[
d\ge10,\quad L\ge d-5,\quad k\ge0
\quad\Longrightarrow\quad
\ker_{\mathbb Q}M(k,L,d)
=\operatorname{span}\{e_p-e_q:\text{columns }p,q\text{ coincide}\}.
\]

It follows that all these columns are independent when \(L\ge d+1\); with the small-width bases this holds for every \(d\ge0\).

This does **not** prove that every scalar Hankel matrix is nonsingular. A joint indicator relation imposes four coordinate equations, whereas a scalar relation only imposes their weighted sum. The stated restriction on scalar relations supported in one residue class modulo four follows after the additional argument and small-width input assessed near the end of this review.

## 1. Inputs that the induction actually needs

The mathematical proof uses these inputs.

1. **All-shift overlap-freeness.** For every \(b\ge0\), \(p>0\), and \(N>0\), if
   \(a(b+i)=a(b+p+i)\) for \(0\le i<N\), then \(N\le p\).
2. **Small critical bases.** For every \(k\ge0\) and \(1\le d\le9\), the columns of \(M(k,d+1,d)\) are independent.
3. **Near-critical bases.** For every \(k\ge0\), every \(10\le d\le36\), and every integer \(d-5\le L\le d+1\), the kernel has the duplicate-column description above.

The \(d=0\) critical case is immediate: a column containing the nonzero vector \(v(k)\) cannot be zero. These base inputs are sufficient; no near-critical theorem at widths below ten is needed.

The reviewed note reports an automaton certificate for item 1 and a complete factor-language enumeration with modular ranks for items 2 and 3. I have not independently established the correctness or completeness of those certificates in this audit. They remain assumptions here until the separate finite review accepts them. In particular, the finite enumeration must cover **every** legal ambient factor of length \(L+d\), not merely a long prefix of the fixed point.

The algebraic use of modular rank is correct: a maximal minor that is nonzero modulo the stated prime is a nonzero integer minor and hence proves rational independence. Replacing the fourth indicator row at each position by a single all-ones row plus the first three indicator rows also preserves the row space, because the four indicators sum to one at every position.

Two additional substitution facts used at the end can be checked directly, without the finite rank computation. The four third images are

\[
\begin{array}{c|c}
x&\mu^3(x)\\\hline
1&12232314\\
2&23141232\\
3&12231423\\
4&12322314
\end{array}
\]

and each contains a 1. Every interval of 15 consecutive positions contains a complete aligned block of length eight, so it contains a 1. Also, each odd-indexed letter belongs to \(\{2,3,4\}\), directly from the second letters of the four substitution images. Thus every occurrence of 1 has an even global index.

## 2. Induction organization and support trimming

For a fixed width, independence on the first \(d+1\) rows implies independence on any longer window with the same origin. Thus the finite critical bases extend to all \(L\ge d+1\). At a near-critical base width, the tested lengths already cover \(d-5\le L\le d+1\). This initializes the complete claim for each \(10\le d\le36\).

Now fix \(d\ge37\), and assume the full near-critical claim at all smaller widths at least ten. Let \(P\ne0\) have coefficient support in \(\{0,\ldots,d\}\) and satisfy

\[
P(T)v(t)=0\qquad(k\le t<k+L),\qquad L\ge d-5.
\]

If the first and last nonzero coefficients occur at \(r\) and \(r+d_0\), write \(P=z^rP_0\). Then

\[
P_0(T)v(t)=0\qquad(k+r\le t<k+r+L).
\]

When \(10\le d_0<d\), the induction hypothesis applies because \(L\ge d-5\ge d_0-5\). A duplicate relation at the shifted origin becomes the same duplicate relation with both column offsets increased by \(r\), so the resulting offsets still lie in \(\{0,\ldots,d\}\). When \(d_0<10\), we have \(L\ge32>d_0\), and the small critical independence statement rules out the relation. The case \(d_0=0\) is again immediate.

Consequently it is enough to consider

\[
\deg P=d,\qquad P(0)\ne0,
\]

with a nonzero degree-\(d\) coefficient. Both endpoint conditions are subsequently used, and the trimming argument supplies them legitimately.

## 3. Exact vector descent

Write

\[
P(z)=A(z^2)+zB(z^2),\qquad U=A(T)v,\qquad V=B(T)v.
\]

The substitution gives \(v(2t)=Ev(t)\) and \(v(2t+1)=Ov(t)\). With the column conventions of the source, the coordinate expansions are

\[
Y_0=EU+OV=
\begin{pmatrix}
U_1+U_3\\ U_2+V_1+V_4\\ U_4+V_2\\ V_3
\end{pmatrix},
\qquad
Y_1=OU+ETV=
\begin{pmatrix}
TV_1+TV_3\\ U_1+U_4+TV_2\\ U_2+TV_4\\ U_3
\end{pmatrix}.
\]

These give exactly

\[
\begin{aligned}
U_1&=Y_{0,1}-Y_{1,4},&U_3&=Y_{1,4},\\
(T-1)U_2&=T(Y_{0,2}+Y_{0,4})-Y_{1,1}-Y_{1,3},\\
(T-1)U_4&=Y_{0,1}+TY_{0,3}-Y_{1,2}-Y_{1,4}.
\end{aligned}
\]

If both tests vanish at \(m_A\) consecutive parent indices, these identities imply that \((T-1)U\) vanishes at the first \(m_A-1\) indices. The one-row loss is necessary for the shifted \(Y_0\) terms and for differencing the first and third coordinates. The source accounts for it.

### 3.1 The A window

The complete pairs \(2t,2t+1\) in \([k,k+L)\) are precisely

\[
\left[\left\lceil\frac{k}{2}\right\rceil,
\left\lfloor\frac{k+L}{2}\right\rfloor\right).
\]

Thus the stated formulas for \(t_A,m_A,L_A=m_A-1\) are exact.

### 3.2 The B window, including zero origin

Put \(b=\max(0,k-1)\). The polynomial \(zP\) annihilates \(v\) on

\[
[b,k+L-1),
\]

because \((TP(T)v)(t)=P(T)v(t+1)\). This assertion uses no negative-indexed sequence value when \(k=0\).

The even part of \(zP(z)=zA(z^2)+z^2B(z^2)\), expressed in the parent variable, is \(zB(z)\). Applying the preceding descent to this part gives \((T-1)TB(T)v=0\) on the parent window beginning at \(\lceil b/2\rceil\). Reindexing forward once gives \((T-1)B(T)v=0\) beginning at \(t_B=\lceil b/2\rceil+1\). Therefore the stated \(m_B,L_B=m_B-1\) are correct.

The following table makes every origin boundary explicit; it holds for all positive \(L\) for which the displayed descended lengths are used, and in particular for the induction range \(L\ge32\).

| Origin | \(t_A\) | \(t_B\) | \(L_A\) | \(L_B\) |
|---|---:|---:|---:|---:|
| \(k=2q\), \(q\ge0\) | \(q\) | \(q+1\) | \(\lfloor L/2\rfloor-1\) | \(\lfloor(L-1)/2\rfloor-1\) |
| \(k=2q+1\), \(q\ge0\) | \(q+1\) | \(q+1\) | \(\lfloor(L-1)/2\rfloor-1\) | \(\lfloor L/2\rfloor-1\) |

In particular, at \(k=0\), the B window begins at 1, not at a negative parent index. The formulas yield

\[
t_B-t_A\in\{0,1\},\quad
0\le2t_A-k\le1,\quad
0\le2t_B-k\le2.
\]

### 3.3 Degree and length bounds

Set \(m=\lfloor d/2\rfloor+1\). The lower degrees satisfy

\[
\deg((z-1)A)\le m,\qquad
\deg((z-1)B)\le\left\lfloor\frac{d-1}{2}\right\rfloor+1\le m.
\]

For \(d=2q\), the minimum length \(L=d-5=2q-5\) gives
\(\lfloor(L-1)/2\rfloor-1=q-4=m-5\). For \(d=2q+1\), the minimum \(L=2q-4\) gives the same value \(q-4=m-5\). Hence both descended lengths are at least \(m-5\). Moreover \(19\le m<d\) when \(d\ge37\), so both parent matrices fall strictly inside the already established induction range.

## 4. One period for all parent duplicates

Apply the induction hypothesis at width \(m\) separately to the two parent windows. Whenever \(A\ne0\), the polynomial \((z-1)A\ne0\) belongs to the corresponding kernel; the analogous assertion holds for \(B\). At least one part is nonzero, so at least one genuine parent duplicate must exist.

A duplicate at parent offset \(j\) and displacement \(p>0\) has

\[
L_*\le p\le m,\qquad
0\le j\le m-p\le5,
\]

where \(L_*\) is the relevant descended length. Thus all possible duplicate displacements lie in \([m-5,m]\).

Each equality interval begins at \(t_*+j\), with \(t_*\) equal to \(t_A\) or \(t_B\). All such starts lie in \([t_A,t_A+6]\). Every interval has length at least \(m-5\). Therefore any two have an integer intersection of length at least

\[
(m-5)-6=m-11\ge8.
\]

Suppose two such intervals have distinct displacements \(p,q\). On their intersection,

\[
a(t+p)=a(t)=a(t+q).
\]

After translating by \(\min(p,q)\), this is equality of two words at positive distance \(|p-q|\le5\) for at least eight positions. That contradicts input 1. The argument therefore establishes a single common positive displacement \(\tau\) for **all** actual duplicate pairs in both windows, not merely for a chosen decomposition of the lower polynomial.

Every duplicate-difference polynomial in either parent kernel is consequently divisible by \(z^\tau-1\). Thus

\[
z^\tau-1\mid(z-1)A,\qquad
z^\tau-1\mid(z-1)B.
\]

Cancelling the factor \(z-1\) in the polynomial ring gives

\[
S_\tau(z)=1+z+\cdots+z^{\tau-1}\mid A,B.
\]

A zero part causes no exception to this divisibility statement.

## 5. The factorization and its endpoint coefficients

Summing the four coordinates of any original annihilation equation gives \(P(1)=0\), since the coordinates of every \(v(t)\) sum to 1. There is at least one original row because \(L\ge32\).

The divisibility just obtained gives

\[
P(z)=S_\tau(z^2)C(z).
\]

Since \(S_\tau(1)=\tau\ne0\), we have \(C(1)=0\), so \(C=(z-1)D\). It follows that

\[
(1+z)P(z)=(z^{2\tau}-1)D(z)
=(1-z^{2\tau})R(z),\qquad R=-D.
\]

The use of \(P(1)=0\) is essential here; the reviewed source explicitly includes it, so there is no missing divisibility step.

Let \(p_0\) and \(p_d\) be the nonzero endpoint coefficients of \(P\). The factorization yields

\[
R(0)=p_0\ne0,\qquad
\deg R=s=d+1-2\tau,\qquad
[z^s]R=-p_d\ne0.
\]

In particular \(s\ge0\). Because \(\tau\ge m-5\),

\[
s\le d+1-2m+10=
\begin{cases}
9,&d\text{ even},\\
10,&d\text{ odd}.
\end{cases}
\]

The uniform upper bound \(s\le10\) in the note is valid. For even \(d\), the apparent possibility \(\tau=m\) is automatically excluded by the nonnegative degree \(s\); no additional case is required.

## 6. Recurrence propagation with exact endpoints

Define

\[
\delta(t)=v(t)-v(t+2\tau).
\]

A parent duplicate on \([t_*+j,t_*+j+L_*)\) implies, by applying both digit transitions, that

\[
\delta(t)=0\qquad(u\le t<u+2L_*),\qquad u=2(t_*+j).
\]

The estimates already proved give

\[
0\le u-k\le12,\qquad 2L_*\ge2m-10\ge28.
\]

Applying \(1+T\) to the original annihilation loses exactly the final row:

\[
R(T)\delta(t)=0\qquad(k\le t<k+L-1).
\]

For \(s\ge1\), write \(R=\sum_{h=0}^s r_hz^h\), with \(r_0r_s\ne0\). These equations involve exactly the integer interval

\[
J=[k,k+L-1+s).
\]

The known zero block contains \([u,u+s)\), because \(2L_*\ge28\ge s\). This block is inside \(J\): its left endpoint is at least \(k\), and

\[
(k+L-1+s)-u\ge L-13+s\ge s.
\]

Here \(L\ge32\), so there is ample room at the right endpoint.

The recurrence now propagates zeros throughout \(J\). To propagate left, use the equation at \(t=u-1\) to solve for \(\delta(u-1)\), using \(r_0\ne0\), then repeat down to \(t=k\). To propagate right, use the equation at \(t=u\) to solve for \(\delta(u+s)\), using \(r_s\ne0\), then repeat up to the last recurrence row \(t=k+L-2\). Every recurrence used lies in the established interval. This proves \(\delta=0\) at all integer positions in \(J\).

For every \(0\le j\le s-1\) and every original row \(k\le t<k+L\),

\[
k\le t+j\le k+L+s-2,
\]

which is exactly within \(J\). Hence

\[
z^j(1-z^{2\tau})
\]

is a true duplicate-column annihilator on **all \(L\) original rows**. The endpoint \(j=s-1\) uses the final known zero \(\delta(k+L+s-2)\), which is included, not omitted. Its higher column offset is

\[
(s-1)+2\tau=d.
\]

Thus all produced column pairs belong to the original matrix. The shortened recurrence window causes no deficit in the final original row because its stencil extends by \(s\) positions.

When \(s=0\), no propagation and no list of these duplicate polynomials is required. The source correctly treats this separately in the next step.

## 7. Removal of the alternating remainder

Polynomial division gives

\[
R=(1+z)W+r,\qquad \deg W\le s-1,
\]

with \(W=0\) when \(s=0\). Cancelling \(1+z\) in the factorization yields

\[
P=(1-z^{2\tau})W+rF_\tau,
\qquad
F_\tau(z)=\frac{1-z^{2\tau}}{1+z}
=\sum_{j=0}^{2\tau-1}(-1)^jz^j.
\]

For \(s\ge1\), the first summand is a linear combination of the genuine duplicate relations just proved. For \(s=0\), it is zero. Therefore \(rF_\tau(T)v=0\) on the original rows in all cases.

At any nonnegative row origin \(t\), the first coordinate of \(F_\tau(T)v(t)\) is

\[
\sum_{j=0}^{2\tau-1}(-1)^j\mathbf1_{a(t+j)=1}
=(-1)^t\#\{j:0\le j<2\tau,\ a(t+j)=1\}.
\]

All nonzero terms have this same sign because occurrences of 1 have even global positions. The count is positive because \(2\tau\ge2(m-5)\ge28\ge15\). Thus this coordinate is nonzero on every row, and \(r=0\).

This proves that \(P\) lies in the span of true duplicate differences. If \(s=0\), it instead gives \(P=0\), contradicting the chosen nonzero relation; this correctly rules out that case. No exceptional relation survives at \(s=0\) or at either origin parity.

For completeness, a spanning statement gives the stated basis statement: choose one representative column in each equality class, and take the difference between every other column and its representative. These differences are linearly independent in coefficient space and span exactly the duplicate-relation subspace. Consequently they form a kernel basis after the preceding argument identifies that subspace with the full kernel.

Finally, for \(L\ge d+1\), no two distinct columns at offsets in \(\{0,\ldots,d\}\) can coincide, since their displacement is at most \(d<L\). Thus the kernel vanishes. This establishes the critical-length assertion, subject to the same finite inputs.

## 8. Additional check of the scalar residue-class consequence

This section checks the written infinite consequence of the joint theorem. It does not replay either proposed small scalar certificate.

Let a scalar Hankel kernel vector have support in one residue class modulo four. After trimming its endpoints and shifting the origin, write its polynomial as \(Q(z^4)\), where \(\deg Q=e\) and the constant and degree-\(e\) coefficients are nonzero. A Hankel matrix containing this support has at least \(4e+1\) rows. Keeping the first \(4e+1\) annihilation equations is legitimate.

A window of \(4e+1\) consecutive rows contains at least \(e-1\) complete aligned blocks of four rows, at consecutive parent indices. If the origin is congruent to 0 or 3 modulo four, it contains \(e\) such blocks; if the origin is congruent to 1 or 2, it contains \(e-1\). This includes origin zero.

The numerical columns for \(\mu^2(1),\ldots,\mu^2(4)\) are

\[
N=\begin{pmatrix}
1&2&1&1\\
2&3&2&4\\
2&1&3&2\\
3&4&2&3
\end{pmatrix},\qquad \det N=10.
\]

At each complete block, the four scalar equations therefore imply \(NQ(T)v=0\), and invertibility gives \(Q(T)v=0\). For \(e\ge10\), the parent window length \(L'\ge e-1\) is sufficient for the joint classification at width \(e\).

All parent duplicate displacements are in \(\{e-1,e\}\). Their starts differ by at most one. If both displacements occur, the equality intervals have an intersection of length at least \(e-2\ge8\); subtracting the displacements gives a repeated segment at distance one, contrary to overlap-freeness. Hence there is a common displacement.

If it is \(e-1\), the only possible duplicate pairs are \((0,e-1)\) and \((1,e)\). Since both endpoint coefficients of \(Q\) are nonzero, both pairs must be present. Their equalities on two intervals starting one position apart combine to give an equality of length at least \(L'+1\ge e\) at displacement \(e-1\), again impossible. If the common displacement is \(e\), the only pair is \((0,e)\), so \(Q\) is a nonzero multiple of \(1-z^e\). The original scalar relation then gives equality for \(4e+1\) positions at distance \(4e\), also impossible.

Thus the large-width residue-class argument is correct. The finite cases \(1\le e\le9\) still require acceptance of the separate direct residue calculation or the all-shift scalar nonsingularity claims through order 37. The \(e=0\) case is immediate, because every scalar letter is nonzero. The reduction in the note from a small witness to a singular Hankel matrix of order \(4e+1\) is logically correct: retain those rows and pad the coefficient vector with zeros through that width.

## 9. Corrections, clarifications, and remaining obligations

**No mathematical correction is required in the reviewed infinite step.** The following optional clarifications would make a presentation easier to audit:

- State the strict inequality \(19\le m<d\) when invoking induction.
- State the trivial critical base \(d=0\) explicitly.
- Keep the endpoint coefficients of \(R\) explicit: \(R(0)=p_0\) and \([z^s]R=-p_d\).
- Include the parity table or the recurrence endpoint calculation if the proof is expanded for publication.
- Give different names to the lower endpoint \(\max(0,k-1)\) and the later degree \(\deg R\), both called \(s\) locally in the source. Their scopes are clear, so the current reuse is not an error.

Remaining obligations outside this audit are:

1. Validate that the overlap-freeness computation proves the universal all-shift statement, including origin zero and all positive displacements.
2. Validate the completeness of the legal factor language and the exact finite rank cases used to initialize induction.
3. Validate the small scalar residue cases before treating the entire scalar corollary as independently checked.

The induction contains no further unresolved mathematical assumption beyond those stated inputs. This review does not certify the full scalar Hankel conjecture, a prize submission, a machine-checked proof, or the authenticity of uninspected computational logs.
