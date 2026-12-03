# An exact obstruction to the unrestricted entrywise quarter condition

## Result

Use the completed odd-prime kernel \(A_{ij}\) and full kernel
\(\Gamma_{ij}\) from the frozen complete-mean operator packet.
The proposed auxiliary condition
\[
A_{2i,2j}\ge\frac14A_{ij}\qquad\text{for all }i,j\ge1
\tag{Q}
\]
is false. Specifically,
\[
\boxed{
A_{2,102}-\frac14A_{1,51}
=-\frac{2468372886874160914872977199488486448801800134888051335749279776926679}
{8772283007778131352823139636742473566159054123974495506287948283353497600}
<0.}
\tag{1}
\]
Both compared A entries are strictly positive.

This is a deduction from the already frozen and independently replayed
\((4,102)\) stress certificate. It requires no new coefficient
computation, kernel scan, or larger range. Every prime-power and cutoff
normalizer is retained.

The refuted pair \((1,51)\), and its double \((2,102)\), have equal
two-adic valuations within each pair. Their complete power-of-two
aggregation is positive. Thus (1) refutes the universal premise (Q),
but it does not refute the first condition \(A_{ij}\ge0\), show a
negative \(\Gamma\) entry, or settle the sufficient condition restricted
to unequal two-adic valuations. The exact remaining aggregate condition
is stated in Section 4.

## 1. Definitions and the finite support used here

For squarefree d, write
\[
C_d(x)=\prod_{e\mid d}(1-x^e)^{\mu(d/e)},\quad C_1=1-x,
\quad R_d=C_d^{\mu(d)},\quad
G_d=R_d^{1/2}-R_d^{-1/2},\quad g_k(d)=[x^k]G_d.
\]
The powers are the constant-one formal binomial powers.
Choose each prime p independently with inclusion probability
\(1/(p+1)\). For a cutoff at least \(\max(i,j)\), the completed
odd-prime kernel is
\[
A_{ij}=\sum_{\substack{a\mid\gcd(i,j)\\a\ {\rm odd}}}\frac1a
\mathbb E_{\rm odd}\!\left[
{\bf1}_{\operatorname{rad}(a)\mid D}\,
g_{i/a}(D)g_{j/a}(D)\right].
\tag{2}
\]
The full kernel \(\Gamma\) uses all primes and all divisors a.
The prior packet proves cutoff stability, positive semidefiniteness,
and the exact target identity
\[
e_n=\frac12\sum_{i=1}^{n-1}\Gamma_{i,n-i}.
\tag{3}
\]

Here \(\gcd(1,51)=1\) and \(\gcd(2,102)=2\), so only a=1
occurs in (2). There are no missing nonzero odd prime-power terms.
The first entry is determined by the odd primes through 51; the second
by the odd primes through 102. The latter set is exactly
\[
\{3,5,7,11,13,17,19,23,29,31,37,41,43,47,
53,59,61,67,71,73,79,83,89,97,101\}.
\]
The earlier certificate retained all 27 primes through 106, including
2 and 103. Prime 103 is inert at both needed coefficients, and all odd
primes greater than 51 are inert in the lower entry. Their normalizing
factors cancel by averaging the two possible inclusion states.

Equivalently, the entries agree with the actual odd parts of the
degree-complete moduli at total degrees 52 and 104. Additional permitted
higher odd powers vanish because they cannot divide the relevant gcd.
Thus this is not an incomplete fixed-modulus tail example.

## 2. Extracting the two A entries from the existing certificate

For every squarefree odd d,
\[
g_1(d)=-1,\qquad g_2(d)=-1/2,\qquad g_4(d)=-5/16.
\tag{4}
\]
These identities were proved in the operator packet. Briefly, through
degree four the only active odd prime is 3:
\[
R_d(x)\equiv(1-x)(1-x^3)^{-\epsilon_3}\pmod{x^5}.
\]
Including 3 changes G by
\[
\frac{x^3}{2}\{(1-x)^{1/2}+(1-x)^{-1/2}\}
\pmod{x^5}.
\]
The expression in braces has zero linear coefficient. Hence g4, as
well as g1 and g2, is independent of the selected odd primes.

Let S and T be the exact two values already recorded for
\(\Gamma_{4,102}\):
\[
S=\mathbb E_{\rm all}\bigl[g_4(D)g_{102}(D)\bigr],
\qquad
T=\frac12\mathbb E_{\rm all}\bigl[
{\bf1}_{2\mid D}g_2(D)g_{51}(D)\bigr].
\tag{5}
\]
They are respectively the a=1 and a=2 terms. The frozen values are
\[
S=
\frac{1605605190844172022220933981914443978942882115342651291295721085573403}
{1275968437495000924047002128980723427804953327123562982732792477578690560}
>0,
\]
\[
T=-\frac{4308942631166903222097005785039217}
{5633264965456720078708643248000204800}<0,
\qquad S+T>0.
\tag{6}
\]

For odd d, the prime-two relation is
\[
R_{2d}(x)=R_d(-x)^{-1},
\qquad
g_k(2d)=(-1)^{k+1}g_k(d).
\tag{7}
\]
Both indices in S are even, so including 2 leaves their product
unchanged. Therefore S is the odd-prime average of the same product.
Using (4) gives
\[
S=-\frac5{16}\mathbb E_{\rm odd}g_{102}(D),
\qquad
A_{2,102}=-\frac12\mathbb E_{\rm odd}g_{102}(D)
=\frac85S.
\tag{8}
\]

For T, inclusion of 2 has probability \(1/3\), and the dilation
weight is \(1/2\). Equation (7) gives
\(g_2(2d)=+1/2\) and \(g_{51}(2d)=g_{51}(d)\).
Thus
\[
T=\frac1{12}\mathbb E_{\rm odd}g_{51}(D),\qquad
A_{1,51}=-\mathbb E_{\rm odd}g_{51}(D)=-12T.
\tag{9}
\]
In particular, the exact forced-prime probability has not been dropped.
Combining (8) and (9) yields
\[
A_{2,102}-A_{1,51}/4=\frac85S+3T,
\]
whose reduced exact value is (1). This proves the obstruction.

## 3. What the counterexample does and does not invalidate

The two entries themselves are
\[
A_{1,51}=
\frac{4308942631166903222097005785039217}
{469438747121393339892386937333350400}>0,
\]
\[
A_{2,102}=
\frac{1605605190844172022220933981914443978942882115342651291295721085573403}
{797480273434375577529376330612952142378095829452226864207995298486681600}
>0.
\]
The implication in the prior packet, namely that its two universal
entrywise assumptions would suffice, remains logically correct.
Its unrestricted quarter premise cannot hold as stated.

The exact complete p=2 aggregation for the refuted pair is
\[
\Gamma_{2,102}=A_{2,102}+\frac16A_{1,51}
=\frac85S-2T>0.
\tag{10}
\]
The added term has a positive sign because the divided indices
\((1,51)\) are both odd. A negative quarter defect is therefore
compatible with this positive complete entry.

The same two input scalars also distinguish a neighboring pair with
unequal two-adic valuations:
\[
A_{4,102}-\frac14 A_{2,51}
=S+\frac32T>0,
\qquad
\Gamma_{4,102}=S+T>0.
\tag{11}
\]
Indeed, with \(a_j=-\mathbb E_{\rm odd}g_j(D)\), the frozen
values imply the strict exact interval
\[
\frac25<\frac{a_{102}}{a_{51}}<\frac12.
\tag{12}
\]
The upper endpoint explains the failure in (1); the lower endpoint
explains the positive quarter defect in (11). These are scalar
consequences of the same certificate, not additional coefficient tests.

Thus the following assertions remain distinct:

| Assertion | Status established here |
| --- | --- |
| \(A_{ij}\ge0\) for every positive i,j | Not decided |
| \(A_{2i,2j}\ge A_{ij}/4\) for every positive i,j | Refuted by (1,51) |
| Quarter inequality whenever \(v_2(i)\ne v_2(j)\) | Not decided |
| Every completed \(\Gamma_{ij}\ge0\) | Not decided |
| Every complete coefficient \(e_n\ge0\) | Not decided |

## 4. The exact weaker requirement on unequal-valuation towers

The existing full aggregation identity is
\[
\Gamma_{ij}=\frac{2+(-1)^{i+j}}3 A_{ij}
+\sum_{v=1}^{v_2(\gcd(i,j))}
\frac{(-1)^{(i+j)/2^v}}{3\cdot2^v}
A_{i/2^v,j/2^v}.
\tag{13}
\]
For a primitive pair u,v with \(\min(v_2(u),v_2(v))=0\), set
\(c_t=A_{2^tu,2^tv}\).

If u and v are both odd, then
\[
\Gamma_{u,v}=c_0,\qquad
\Gamma_{2^tu,2^tv}
=c_t+\frac13\sum_{k=0}^{t-1}2^{k-t}c_k\quad(t\ge1).
\tag{14}
\]
Every weight is positive. Under the separate assumption that the
A entries are nonnegative, no quarter inequality is needed anywhere
on these equal-valuation towers. The witness (1,51) belongs here.

If exactly one of u,v is even, then
\[
\Gamma_{u,v}=c_0/3,\qquad
\Gamma_{2^tu,2^tv}
=c_t+\frac13\sum_{k=1}^{t-1}2^{k-t}c_k
-\frac{c_0}{3\cdot2^t}\quad(t\ge1).
\tag{15}
\]
Hence the exact necessary and sufficient condition for this entry is
\[
\boxed{
3\cdot2^t c_t+\sum_{k=1}^{t-1}2^k c_k\ge c_0.}
\tag{16}
\]
The sum is empty at t=1. This condition tolerates some negative local
quarter defects as long as the accumulated weighted balance suffices.
It is an identity-level criterion, not a newly proved inequality.

One stronger sufficient route is to prove \(A_{ij}\ge0\) for all
positive indices and the quarter inequality for **every pair with
unequal two-adic valuations**. This includes doubled pairs whose
indices are both even; checking only literally mixed-parity pairs
would not suffice.

For completeness, let
\(B_t=\Gamma_{2^tu,2^tv}-c_t/3\).
On an unequal-valuation tower, \(B_0=0\), and (13) yields
\[
B_{t+1}=\tfrac12B_t+\tfrac23(c_{t+1}-c_t/4).
\]
The stated restricted quarter assumption would preserve \(B_t\ge0\).
Equal-valuation towers are already handled by (14).
This proves the refined sufficient implication and pinpoints the
remaining obligation, without asserting its premises.

## 5. Reproduction, provenance, and contribution disclosure

The input report is FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md,
SHA256 312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e.
Its exact author result has SHA256
fdbb6b0ab79d33e5118c0e1a56d93630de5b721819838a2c0c9e51377603f6b7.
The separate root replay, using 32 cores and a different algebraic
square-root engine, has SHA256
895c8a79ec697ae0a67c81993d02c34ab1408b7fba3dae6dba15096d2a5a4f2f.
The source-bound input review has SHA256
96dba0c34b002db7a1d5992e9f2faf4eb0dbed6c9dc6858e2b7d069bc1b16bc0.

The new checker binds those four exact inputs, confirms agreement
between their S,T values, and performs only the rational operations
in (8)--(12). It imports and executes no coefficient engine.
Its sibling-relative paths work in both the scratch and published
nonnegativity layouts.

The present author derived the conversion and counterexample.
Root checked the structural S,T conversion before the packet was
frozen; that exchange is a derivation contribution, not an independent
whole-packet approval. The independent verification of the underlying
stress certificate predates this new deduction and remains separate.

All source material is from tharunekam/open-math-agents. The predecessor
packet is unchanged. There is no remote write, new Lean invocation,
coefficient range scan, full-sign claim, or novelty claim.
