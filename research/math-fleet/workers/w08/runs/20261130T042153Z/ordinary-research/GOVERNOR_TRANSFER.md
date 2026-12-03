# A quantitative transfer from consecutive governor numbers to full window payment

## Positive implication

For m≥1 write C(m)=binomial(2m,m), and call m a governor number when m divides
C(m). For a fixed width L≥1 define

\[
\begin{aligned}
G_L&=\{n\ge L:\ (n-j)\mid C(n-j)\text{ for every }0\le j<L\},\\
W_L&=\{n\ge L:\ \prod_{j=0}^{L-1}(n-j)\mid C(n)\}.
\end{aligned}
\]

The exact implication below controls every unprescribed large prime. It gives
a concrete sufficient endpoint-selection condition, with the remaining small
prime exceptions explicitly bounded as a function of height.

**Finite-height transfer theorem.** For each L and integer X≥L, the computable
quantity E_L(X) defined below satisfies

\[
\#(W_L\cap[L,X])\ \ge\ \#(G_L\cap[L,X])-E_L(X).
\tag{1}
\]

In particular, more than E_L(X) governor-run endpoints at height X force a full
window witness at or below X. No lower bound on governor runs is asserted here.
For fixed L, one also has E_L(X)=O_L(X^{1-\theta_L}), where an explicit choice is

\[
\theta_L=\frac{\log(6/5)}{\log(2\max(2,L-1))}>0.
\tag{2}
\]

Consequently any positive upper density of length-L governor runs, or a lower
bound much larger than X^{1-θ_L} along an unbounded sequence of heights, would
give infinitely many full window witnesses. Merely knowing that each single
shift is a governor infinitely often does not supply this joint lower bound.

## 1. Exact inheritance of large-prime payment

Let p be prime, j<p, and p divide m. Write m=pq. The checked boundary identity
at exponent one gives

\[
V_p(m+j)=V_p(j)+V_p(q)+\lfloor2j/p\rfloor v_p(2q+1)
\ge V_p(q)=V_p(m).
\tag{3}
\]

Thus a governor m passes its p-payment to m+j whenever p>j. Equality holds
when 2j<p. This uses the checked identity twice, with offsets j and zero;
no choice of the exact exponent v_p(m) is necessary.

If n∈G_L and p≥L, p divides at most one window term: the difference of two
different offsets has absolute value less than p. If that term is m=n−j,
then j<p, and

\[
v_p\!\left(\prod_{j<L}(n-j)\right)=v_p(m)
\le V_p(m)\le V_p(n).
\]

Therefore **every prime p≥L is paid simultaneously**. Only the fixed finite
set of primes p<L remains. This is an exact implication for each endpoint,
not an inference from separate finite-prime feasibility statements.

## 2. Window valuation costs only one high valuation plus a fixed constant

For a prime p set

\[
c_p=v_p((L-1)!),\qquad M_p(n)=\max_{0\le j<L}v_p(n-j).
\]

Then, for every n≥L,

\[
v_p\!\left(\prod_{j<L}(n-j)\right)\le M_p(n)+c_p.
\tag{4}
\]

Indeed, for each a≥1 at most 1+⌊(L−1)/p^a⌋ of the window terms are divisible
by p^a. There are no such terms for a>M_p(n). Summing over a and using
Legendre's formula proves (4).

Hence, for any integer t≥0, p-payment can fail only if either some window
term is divisible by p^{t+1}, or V_p(n)<t+c_p.

## 3. Exact finite-height exception bound

For p<L and t≥0 define

\[
\begin{aligned}
H_p(L,X,t)&=\#\{L\le n\le X:\ \exists j<L,\ p^{t+1}\mid n-j\},\\
A_p(L,X,T)&=\#\{L\le n\le X:\ V_p(n)<T\}.
\end{aligned}
\]

Let K=X−L+1. Define

\[
E_L(X)=\min\left(K,\sum_{p<L}\min_{t\ge0}
 \bigl[H_p(L,X,t)+A_p(L,X,t+c_p)\bigr]\right).
\tag{5}
\]

For any thresholds, equation (4) and a union bound bound small-prime failures
by the corresponding sum. Choosing each minimizing threshold therefore gives
E_L(X) as an upper bound. Combined with (3), this proves (1). All quantities
remain exact integers. If X<p^D, thresholds beyond D cannot improve a summand:
the high-valuation event is already empty and the low-carry count is increasing.

The high-valuation term is particularly simple. Put P=p^{t+1}. If P≤L then
H_p=K. If P>L, the admissible residues of n modulo P are 0,…,L−1, so

\[
H_p=L\left\lfloor\frac{X+1}{P}\right\rfloor
 +\min(L,(X+1)\bmod P)-L.
\tag{6}
\]

The low-carry term A_p is computable by a two-state digit automaton with an
upper-bound state enforcing n≤X. For each digit a, incoming carry c and
outgoing carry b satisfy b=1 exactly when 2a+c≥p. Sum over all admissible
digit strings and record the number of outgoing carries. Subtract the count
through L−1. This counts endpoints through height X without enumerating them.

The provided code processes digits from high to low, guesses the incoming
carry consistently with the outgoing carry, and finally requires the lowest
incoming carry to be zero. Every number has a unique consistent carry path.

## 4. Explicit power saving

Let D_p be the least positive integer with X<p^{D_p}. For odd p=2h+1, weighting
each outgoing carry by 1/2 gives transition matrix

\[
\begin{pmatrix}h+1&h/2\\h&(h+1)/2\end{pmatrix}.
\]

Its maximum row sum is (3p+1)/4≤5p/6. For p=2 both row sums are 3/2≤5p/6.
Induction on the number of digits therefore gives the finite moment bound

\[
\sum_{0\le n<p^D}2^{-V_p(n)}\le(5p/6)^D.
\]

It follows that

\[
A_p(L,X,t+c_p)\le 2^{t+c_p}(5p/6)^{D_p}.
\tag{7}
\]

Take B=max(2,L−1), θ=log(6/5)/log(2B), and t_p=⌊θD_p⌋. Because
(5/6)2^θ=B^{-θ}≤p^{-θ}, (7) is at most

\[
2^{c_p}p^{(1-\theta)D_p}
\le2^{c_p}p^{1-\theta}X^{1-\theta}.
\]

Also a union over the L shifts gives

\[
H_p\le L\lfloor X/p^{t_p+1}\rfloor<LX^{1-\theta}.
\]

Consequently an explicit, though coarse, version of (2) is

\[
E_L(X)\le
\left[\sum_{p<L}\bigl(L+2^{c_p}p^{1-\theta}\bigr)\right]X^{1-\theta}.
\tag{8}
\]

For L=1 or 2 the small-prime set is empty, and G_L⊆W_L holds with no exception.
For larger L, the exact digit calculation is considerably sharper than (8).

## 5. Computed height certificates and precise interpretation

`governor_transfer.py` minimizes (5) using exact digit histograms. The complete
integer counts and chosen thresholds are in `finite_height_audit.json`.
For width nineteen the computed upper bounds are:

| Height X | E_19(X)/(X−18), approximately |
|---:|---:|
| 10^12 | 1 (the bound is uninformative here) |
| 10^24 | 0.0422831177969 |
| 10^48 | 0.0000310113296818 |
| 10^96 | 0.0000000000474816443837 |

These bounds apply to **possible small-prime exceptions**, not to the fraction
of successful endpoints. For example, at 10^48 the exact exception bound is

    31011329681805856038691138909344694629675942.

More than that many length-nineteen governor runs below 10^48 would force a
full width-nineteen witness. The computation neither asserts that such a run
exists nor supplies a count for those runs. The unresolved correlation of
governor numbers is the substantive all-prime input.

Validation was confined to the new digit distribution, interval-count formula,
window-cost inequality, and transfer implication: 50 distribution cases with
2,415 direct binomial comparisons; 756 interval counts; 9,242 window-cost
checks; and 3,018 direct small transfer cases. The large-height computation
uses digit DP, not a repeat of the previous endpoint sweep.

## Provenance and limits

The boundary identity is the unchanged w10 source at same-repository commit
`c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`, SHA256
`19b10e83768b00b391f2f7b4a6ec038dc829bb91abc9cdf25edb7a3ae60f5a1b`.

Pomerance's [2015 paper](https://math.dartmouth.edu/~carlp/amm2015.pdf), Section 7,
Theorem 4 on p. 642, already relates one shifted governor condition to one
shifted-factor divisibility condition up to density-zero exceptions. The
present full-product implication and explicit finite-height bound are a
natural extension for this research route; no priority claim is made.

This is an ordinary mathematical derivation and exact integer audit. No Lean
compilation or catalog closure is claimed. In particular, positive density
of the single governor set would not by itself imply positive density of
consecutive runs. The checked prime-power size obstruction is necessary for
primes p>2(L−1); it must not be extended uniformly to smaller primes, where an
initial carry can change the threshold. The separate `SMOOTH_COUNTERFAMILY.md`
imposes the stronger filter that every whole-window prime-power contribution
has square below 2n, including at the small primes, and shows that even this
filter can coexist with finite-prime payment and a fresh-prime failure.
