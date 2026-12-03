> Readable display copy of [PRIME_EXTENSION_IDENTITY.md](PRIME_EXTENSION_IDENTITY.md). The frozen reviewed source and its hash are preserved. This copy replaces only 6 carriage-return bytes immediately before `m` with the two literal TeX characters `\r`, restoring `\rm`. `DISPLAY_COPY.json` records both byte identities.

# Exact aggregate transfer when an odd prime is adjoined

## Result

Let `L` be a positive odd integer and `p` an odd prime not dividing `L`.
For `p <= n < 2p`, adjoining `p` to the modulus changes the normalized
degree-`n` cyclotomic average by a signed coefficient at degree `n-p`:

\[
\boxed{\mathcal H_{pL}(n)=\mathcal H_L(n)
 +\frac{\mathcal T_L(n-p)}{p+1}.}
\tag{1}
\]

The definitions below apply whether or not `L` is squarefree. The signed
quantity `T_L(k)` ignores prime powers and is unchanged when primes larger
than `k` are adjoined. Consequently, for the actual odd-divisor sequence,

\[
\boxed{A_{2m}(1)=\mathcal H_{O_m}(2m)
 +\sum_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}
       \frac{\tau_{2m-p}}{p+1}\qquad(m\ge1),}
\tag{2}
\]

where `tau_k` is a universal signed average at the smaller prime cutoff `k`.
Every correction in (2) has an odd index strictly smaller than `m`.

These are ordinary formal-series identities, not positivity assertions.
In fact `T_L(1)=-1` for every `L`, so

\[
\boxed{\mathcal H_{pL}(p+1)=\mathcal H_L(p+1)-\frac1{p+1}.}
\tag{3}
\]

Thus even the complete normalized average need not increase when a prime
is adjoined. The full quarter-dilation comparison reduces to the explicit
weighted correction formula in Section 5.

## 1. Definitions, normalization, and source scope

Work in `Q[[x]]`. For every positive integer `d`, let

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad
H_d(x)=\frac{C_d(x)+C_d(x)^{-1}}2-1,
\qquad S_d(x)=\frac{C_d(x)-C_d(x)^{-1}}2.
\tag{4}
\]

The constant coefficient of `C_d` is one, so all inverses exist.
Write `h_d(k)=[x^k]H_d` and `s_d(k)=[x^k]S_d`.
Both `H_d` and `S_d` have constant coefficient zero, while `H_d` also has
zero linear coefficient.

For any positive odd `L`, put

\[
D(L)=\prod_{q\mid L}(1+1/q),
\]

where the product ranges over distinct prime divisors. Define

\[
\mathcal H_L(k)=\frac1{D(L)}\sum_{d\mid L}\frac{h_d(k)}d,
\qquad
\mathcal T_L(k)=\frac1{D(L)}\sum_{d\mid L}\frac{\mu(d)s_d(k)}d.
\tag{5}
\]

The denominator depends only on the prime support of `L`. It is generally
**not** `sum_(d|L) 1/d` when `L` has prime-power factors. The proofs below
use precisely the normalizer in (5), preserving the existing definition
of the actual sequence. Equality with the full divisor-weight sum is used
only where the modulus has explicitly been restricted to squarefree divisors.

The actual sequence has

\[
O_n=\operatorname{oddpart}(n)\prod_{\substack{3\le q\le n\\q\ {\rm prime}}}q,
\qquad A_n(1)=\mathcal H_{O_n}(n).
\tag{6}
\]

The input is the existing w10
[`TWO_ADIC_TRANSFER.md`](https://github.com/tharunekam/open-math-agents/blob/5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02/research/math-fleet/workers/w10/runs/20261130T040152Z/cross-order-research/TWO_ADIC_TRANSFER.md),
Git blob `a9867301ec8eafb699661d9b81582566fd1931ef`, SHA-256
`da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624`.
Its definitions and the identity `C_(pd)=C_d(x^p)/C_d(x)` are reused.
The same-repository branch was refreshed at immutable head
`5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02`; the relevant cross-order packet
remained unchanged. Its prime-cutoff proof addresses primes greater than
the coefficient degree. This note extracts the nonzero correction in the
adjacent range `n/2<p<=n`. No literature novelty claim is made.

## 2. The two exact local congruences

Only the factor `j=1` in (4) can contribute a linear term. Therefore

\[
[x]C_d(x)=-\mu(d).
\tag{7}
\]

Fix `p` prime with `p` not dividing `d`. Set `B=C_d(x)` and `mu=mu(d)`.
The coprime prime-extension identity and (7) give

\[
C_{pd}(x)=\frac{C_d(x^p)}{C_d(x)},\qquad
C_d(x^p)\equiv1-\mu x^p\pmod{x^{2p}}.
\]

Since the square of `x^p` vanishes modulo `x^(2p)`,

\[
C_{pd}\equiv B^{-1}(1-\mu x^p),\qquad
C_{pd}^{-1}\equiv B(1+\mu x^p)\pmod{x^{2p}}.
\]

Adding and subtracting these two congruences proves

\[
\boxed{H_{pd}\equiv H_d+\mu(d)x^pS_d\pmod{x^{2p}},}
\tag{8}
\]

\[
\boxed{S_{pd}\equiv -S_d-\mu(d)x^p(H_d+1)
\pmod{x^{2p}}.}
\tag{9}
\]

No squarefree assumption on `d` is used. In particular `mu(d)=0` is
allowed; then (8) is simply `H_(pd)=H_d` in the stated degree range.
For `p<=n<2p`, extracting degree `n` in (8) gives

\[
h_{pd}(n)=h_d(n)+\mu(d)s_d(n-p).
\tag{10}
\]

For `n<p`, the correction is absent. The strict upper bound `n<2p` is
essential: at degree `2p`, the next coefficient of `C_d(x^p)` can contribute.

## 3. Aggregate transfer, including its companion identity

Because `p` does not divide `L`, the divisors of `pL` split disjointly into
`d` and `pd` for `d|L`. Also `D(pL)=(1+1/p)D(L)`. Substituting (10),

\[
\begin{aligned}
\sum_{e\mid pL}\frac{h_e(n)}e
&=\sum_{d\mid L}\frac1d\left(h_d(n)+\frac1p h_{pd}(n)\right)\\
&=(1+1/p)\sum_{d\mid L}\frac{h_d(n)}d
  +\frac1p\sum_{d\mid L}\frac{\mu(d)s_d(n-p)}d.
\end{aligned}
\]

Dividing by `D(pL)` proves (1). This is cancellation in the complete
weighted divisor average, not a termwise sign claim.

There is a matching exact identity for the signed average. Since
`mu(pd)=-mu(d)`, multiplying (9) by `-mu(d)` gives

\[
\mu(pd)S_{pd}\equiv\mu(d)S_d
+\mu(d)^2x^p(H_d+1)\pmod{x^{2p}}.
\]

Let `rad(L)` be the squarefree product of the primes dividing `L`. The
factor `mu(d)^2` retains precisely the divisors of `rad(L)`, whose weights
sum to `D(L)`. Thus, for `p<=n<2p`,

\[
\boxed{\mathcal T_{pL}(n)=\mathcal T_L(n)
 +\frac{\mathcal H_{\operatorname{rad}(L)}(n-p)
         +\mathbf1_{n=p}}{p+1}.}
\tag{11}
\]

The indicator term is required at `n=p`; it is the constant coefficient
of `H_d+1`. It cannot be omitted. In (1), by contrast, the correction at
`n=p` is zero because `T_L(0)=0`.

For squarefree `L`, a compact series form is possible. Define

\[
G_L(x)=1+\sum_{k\ge0}\mathcal H_L(k)x^k,
\qquad T_L(x)=\sum_{k\ge0}\mathcal T_L(k)x^k.
\]

Then (8)--(11) yield the two diagonal congruences

\[
\boxed{G_{pL}\pm T_{pL}
\equiv\left(1\pm\frac{x^p}{p+1}\right)(G_L\pm T_L)
\pmod{x^{2p}}.}
\tag{12}
\]

Indeed, for squarefree `d`, `mu(d)` is `+1` or `-1`, so

\[
G_L+T_L=\frac1{D(L)}\sum_{d\mid L}\frac{C_d^{\mu(d)}}d,
\qquad
G_L-T_L=\frac1{D(L)}\sum_{d\mid L}\frac{C_d^{-\mu(d)}}d.
\]

No coefficient sign of these two averages is asserted.

## 4. The signed lower-degree coefficient is independent of extra primes

First,

\[
\mathcal T_L(k)=\mathcal T_{\operatorname{rad}(L)}(k),
\tag{13}
\]

because all nonsquarefree divisor terms in (5) have `mu(d)=0`, and the
normalizer is unchanged by taking the radical.

Next let `q>k` be an odd prime not dividing a squarefree modulus `R`.
Modulo `x^(k+1)`, the prime-extension identity gives
`C_(qd)=C_d^(-1)`, hence `S_(qd)=-S_d`. The Möbius factor changes sign too:

\[
\mu(qd)s_{qd}(k)=\mu(d)s_d(k).
\]

Adjoining `q` therefore multiplies the signed numerator by `1+1/q`,
exactly the change in the normalizer. It follows that

\[
\mathcal T_{qR}(k)=\mathcal T_R(k)\qquad(q>k).
\tag{14}
\]

Put

\[
P_k=\prod_{\substack{3\le q\le k\\q\ {\rm prime}}}q,
\qquad \tau_k=\mathcal T_{P_k}(k)\quad(k\ge0).
\tag{15}
\]

The empty product is one, and `tau_0=0`. If `L` contains every odd prime
at most `k`, equations (13) and (14), applied successively to all its
extra prime divisors, give

\[
\boxed{\mathcal T_L(k)=\tau_k.}
\tag{16}
\]

This stabilization concerns the signed `T` average. It does not assume
stabilization of `H_L(k)` after discarding arbitrary prime powers.

Finally, (7) and the inverse-series linear coefficient give
`s_d(1)=-mu(d)`. Hence for every positive odd `L`,

\[
\mathcal T_L(1)
=-\frac1{D(L)}\sum_{d\mid L}\frac{\mu(d)^2}d
=-1.
\tag{17}
\]

Equation (3) follows from (1) and (17), since `p+1<2p` for every odd prime.
This is a universal exact negative correction in the aggregate average,
not a numerical counterexample obtained by searching degrees.

## 5. Actual upper-half primes and the quarter-dilation reduction

For every positive `m`, `oddpart(2m)=oddpart(m)`, so

\[
O_{2m}=O_m
\prod_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}p.
\tag{18}
\]

Each new prime is coprime to `O_m` and occurs to the first power: an odd
prime larger than `m` cannot divide `m` or `2m`. Adjoin these primes one
at a time. For a new `p`, the target degree satisfies `p<=2m<2p`, and
the correction in (1) is `T_L(2m-p)/(p+1)` for the current modulus `L`.
The integer `k=2m-p` is odd and satisfies `1<=k<m`. The current modulus
already contains every odd prime at most `k`, so (16) identifies the
correction as `tau_k/(p+1)`. It does not depend on the order of adjoining
the other new primes. This proves (2).

Define the defect over the smaller common modulus by

\[
\mathcal D_m=\frac1{D(O_m)}\sum_{d\mid O_m}\frac1d
 \left(h_d(2m)-\frac14h_d(m)\right).
\]

Since `A_m(1)=H_(O_m)(m)`, subtracting `A_m(1)/4` from (2) gives

\[
\boxed{A_{2m}(1)-\frac14A_m(1)
=\mathcal D_m+
\sum_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}
\frac{\tau_{2m-p}}{p+1}.}
\tag{19}
\]

Thus the actual sufficient quarter comparison is equivalent to

\[
\boxed{\mathcal D_m\ge
-\sum_{\substack{m<p\le2m\\p\ {\rm odd\ prime}}}
\frac{\tau_{2m-p}}{p+1}.}
\tag{20}
\]

This isolates a precise lower-degree signed correction from a divisor
average at the smaller prime cutoff. It proves neither the sign of all
`tau_k` nor a lower bound on `D_m`. If `2m-1` is prime, its contribution
is exactly `-1/(2m)` by (17); any valid positivity argument must account
for this loss. No assumption that all other corrections have the same
sign is made.

At `m=1`, the prime sum is empty and `O_1=1`, so
`D_1=h_1(2)-h_1(1)/4=1/2`, consistent with the known degree-one boundary.
At `m=2`, the only new prime is three and (19) gives
`3/8-1/4=1/8`, agreeing with the previously documented exact degree-four
witness. These are boundary substitutions in the proved identity, not a
new numerical scan.

## Evidence and limits

All derivations above are coefficient identities in a formal power-series
ring or finite divisor sums. The local calculation retains every term
below degree `2p`, the normalization factors are explicit, and the
squarefree restriction in the companion identity is recorded. No local
compiler, numerical search, workflow, remote write, external project
repository, or general sign assumption was used.

`SOURCE_SNAPSHOT.json` records the exact same-repository input and overlap
snapshot; `MANIFEST.json` binds this packet. Independent mathematical
review, if supplied, has a separate exact-hash record. The remaining
all-index sign problem, the actual universal quarter inequality, and any
use of a partition-moment interpretation remain unproved by this note.
