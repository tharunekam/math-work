# Actual-cutoff compensation and exact full coefficients

This checkpoint continues only `tharunekam/open-math-agents`. The [accepted aggregate checkpoint](AGGREGATE_REDUCTIONS_CHECKPOINT.md) and [verified baseline](CHECKPOINT.md) remain in force: all-index integrality is kernel checked; ordinary proofs establish positivity for indices 2 through 34 and the stated uniform component regions. The work below supplies exact aggregate identities at the prescribed growing cutoff and additional individual positive values. General nonnegativity has not been proved by this work.

## The actual normalization is retained

For \(n\ge2\), put
\[
M_n=n\prod_{p\le n}p,\qquad D_n=\prod_{p\le n}(1+1/p),
\qquad e_n=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d(x)}d,
\]
where \(H_d=(C_d+C_d^{-1})/2-1\), \(C_1=1-x\), and \(C_d=\Phi_d\) for \(d>1\). For every allowed prime \(q>n\),
\[
b(n,q)=n\prod_{p\le n}(p+1)e_n.
\]
The multiplier is positive. Every assertion about a full coefficient below uses this modulus, including its required prime powers, and this normalizer. A squarefree average is explicitly named when it is only one part of the full expression.

## Disjoint compensation for the upper-half primes

The [actual-cutoff compensation theorem](nonnegativity/actual-cutoff-compensation/ACTUAL_CUTOFF_COMPENSATION.md) proves
\[
\boxed{e_n=\mathcal R_n+
\sum_{\substack{n/2<p\le n\\p\text{ prime}}}
\frac{W_{n-p+1}}{p(p+1)}.}
\tag{1}
\]
Here \(W_N\) is the complete even-length logarithmic-partition sum marked by the number of one-parts, with \(W_1=0\). The remainder \(\mathcal R_n\) is the complete block having no upper-half prime as a part, evaluated at
\[
K_n=\prod_{p\le\lfloor n/2\rfloor}p^{v_p(n)+1}
\]
with the prime-support normalizer \(D(K_n)\).

Before adjoining an upper-half prime \(p\), its block has value \(W_{n-p+1}/p\). The new prime scales it by exactly \(1/(p+1)\). Different such blocks are disjoint because two upper-half primes cannot both be parts of a partition of \(n\). Thus a loss \(W_N/(p+1)\) from a positive marked sum is paid by its own block, leaving \(W_N/[p(p+1)]>0\). A negative marked block is attenuated. No general sign for \(W_N\) is assumed.

All small-prime exponents in \(K_n\) are retained. Only the higher powers of an upper-half prime are removed, after proving their contribution vanishes separately on every even-length partition. The argument covers prime two and the prime-target square. The marked-one comparison retains the full normalizer, including two; it does not silently discard an odd-degree local factor.

Equation (1) makes the exact remaining full-coefficient comparison
\[
\mathcal R_n+
\sum_{n/2<p\le n}\frac{W_{n-p+1}}{p(p+1)}\ge0.
\]
A useful sufficient form is \(\mathcal R_n\ge\sum W_{n-p+1}^-/[p(p+1)]\), where \(x^-=\max(0,-x)\). The theorem does not establish this remainder bound. The remainder still contains known negative individual partitions.

## A sharp bound on accumulated marked losses

The separately reviewed [harmonic-budget addendum](nonnegativity/actual-cutoff-compensation/harmonic-budget-addendum/HARMONIC_NEGATIVE_BUDGET.md) combines the exact compensation with w10's two-adic transfer. Fix an odd positive base \(u\) and an integer \(j\ge1\), write \(n_k=2^ku\) for \(1\le k\le j\), and \(n=n_j\), and let \(R_k\) denote the odd-modulus no-upper-half-prime-part remainder for degree \(n_k\). The established odd-average sequence is \(A_m\). If \(N_k\) is the sum of the negative marked blocks at level \(k\), the addendum proves
\[
N_j+\frac1{3n}\sum_{1\le k<j}n_kN_k
\le\frac2n\sum_{\substack{2\le N\le n/2\\N\text{ even}}}\frac{W_N^-}{N}.
\tag{2}
\]
The constant two is optimal for this linear budget on arbitrary nonnegative inputs, even with actual prime incidences retained. This is not a claim that the actual marked sequence realizes the extremal inputs.

Consequently, the explicit sufficient inequality
\[
\boxed{3nR_j+\sum_{1\le k<j}n_kR_k
\ge uA_u+6\sum_{\substack{2\le N\le n/2\\N\text{ even}}}\frac{W_N^-}{N}}
\tag{3}
\]
would imply \(e_n\ge0\) at that endpoint. Together with \(A_u\ge0\) for every odd base, proving (3) for all endpoints would prove the full sign condition. These inequalities remain unproved here. They allow signed remainders, negative marked sums, and negative individual quarter defects; they ask for an accumulated comparison.

## Complete U/V averaging and every power correction

The [degree-complete U/V packet](nonnegativity/sign-recurrence-review/diagonal-uv-balance/DEGREE_COMPLETE_UV_BALANCE.md) supplies a different exact finite decomposition. For squarefree \(d\), set
\[
R_d=C_d^{\mu(d)},\quad F_d=R_d^{-1},\quad U_d=R_d/(1-x).
\]
Under the full squarefree divisor weights \(1/(dD_n)\), let \(u_n,v_n\) be the stabilized coefficients of the averaged \(U_d,F_d\). Then the complete squarefree coefficient is
\[
2h_n=u_n-u_{n-1}+v_n.
\tag{4}
\]
Conditioning on the primes at most \(\sqrt n\) expresses both averages as a finite sum over small cores. Every larger prime remains as its exact factor \((p+F_b(x^p))/(p+1)\), or the dual factor with \(R_b\). Products of distinct large primes exceed \(n\); cross terms whose degrees add to at most \(n\) are still retained. This gives an exact computation and a general identity, without assigning positive signs to the cores.

The additional catalogue powers have the exact conditional formula
\[
\boxed{e_n=\sum_{a\mid n}
\frac{h_{n/a}[\{p:p\mid a\}]}
{a\prod_{p\mid a}(p+1)}.}
\tag{5}
\]
The brackets denote a squarefree mean conditional on including those primes. A forced prime above the lower degree is inert for that coefficient, but its probability factor remains in (5). The correction is not always nonnegative: at the actual index 77 it equals \(-71/66528\). Thus even a proof of squarefree positivity would still need to control the signed power corrections.

## Individual completed coefficients: 53, 77, and 106

The exact full values are:

| Index | Complete normalized coefficient \(e_n\) | Scope |
| ---: | --- | --- |
| 53 | \(1753484317/36404121600>0\) | Necessary base for the step to 106 |
| 77 | \(5912364907323491/102217531259289600>0\) | Completed U/V stress case and all power corrections |
| 106 | \(28769568774539206967/788792245221685985280>0\) | Known negative-fourth-order stress case, completed over all orders |

At 77, the completed \(U\) first difference is negative, while \(V\) pays it; the full coefficient also remains positive after its negative prime-power correction. Root's independent integer-polynomial replay uses 32 cores, separate from the author's 16- and 64-core evaluations.

The [degree-106 packet](nonnegativity/sign-recurrence-review/full-coefficient-106/FULL_COEFFICIENT_106_DISPLAY.md) retains every prime through 106 and the exponent-two factors at both 2 and 53. All four dilations in (5) are accounted for:
\[
e_{106}=h_{106}-\frac12e_{53}+\frac1{5724}.
\]
Its actual odd-modulus quarter defect is
\[
A_{106}-\frac14A_{53}
=\frac{96355459405732115443}{3943961226108429926400}>0.
\tag{6}
\]
The previously reviewed complete fourth-order component \(Q_{4,106}\) remains negative. The exact remainder \(e_{106}-Q_{4,106}\), summing all the other even orders, is positive and exceeds that negative component's magnitude. No individual sign is inferred for the other orders, and the old fourth-order enumeration is not repeated.

These computations establish the three displayed individual points, with 53 serving as the necessary base of the 106 computation. They do not establish positivity throughout the interval 35 through 106. The catalogue values are positive for every allowed auxiliary prime \(q>n\), by the exact scale above.

## Why the fixed-modulus pole obstruction is not a diagonal result

The [cutoff-barrier theorem](nonnegativity/sign-recurrence-review/degree-cutoff-barrier/DEGREE_COMPLETE_CUTOFF_BARRIER.md) makes this distinction exact. For squarefree \(L\), let \(q\) be its least omitted prime and \(a_L(m)=[x^m]V_L\). Then
\[
a_L(m)=v_m\ (m<q),\qquad v_q=a_L(q)-\frac1{q+1}.
\]
For \(L\ge3\), a prime divisor of \(L-1\) gives \(q\le L-1\). Hence every negative degree guaranteed by the existing pole certificate in \([L+2,2L-1]\) omits a relevant prime. The exact tail relation is \(a_L(L+j)=a_L(j)-[x^j]\Pi_L\), where \(\Pi_L\) is the weighted cyclotomic-polynomial part. Thus for \(j<q\), returning to the stabilized prefix gives \(v_j=a_L(L+j)+[x^j]\Pi_L\). The full series is not periodic from degree zero.

This does not rule out an earlier negative diagonal coefficient, and it does not assert that adding primes repairs a sign. It identifies the additional cutoff and polynomial information needed before using that fixed-series obstruction at an actual diagonal degree.

## Evidence and remaining objective

The new source packets and reviews preserve their exact frozen bytes. The compensation and harmonic results have independent ordinary proof reviews; the cutoff theorem has a separate root proof review. The U/V and full-coefficient evaluations retain author certificates and independently implemented integer-polynomial replays with different core thresholds. The degree-106 proof has a separate mathematical and scalar-accounting review, bound to the same source and arithmetic result.

No new sign theorem in this checkpoint was checked in Lean. The prior verified all-index integrality source and runtime remain unchanged. The remaining objective is a valid aggregate comparison at the actual cutoff—such as (3), or signed control of (4)--(5)—rather than a premise that individual cores, marked sums, or power corrections are all nonnegative. No full sign, new positive interval, official catalogue closure, or historical novelty claim is made.
