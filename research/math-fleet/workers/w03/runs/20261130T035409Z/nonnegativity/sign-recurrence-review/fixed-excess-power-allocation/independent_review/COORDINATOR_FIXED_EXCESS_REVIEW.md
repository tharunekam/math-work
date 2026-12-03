# Independent review: simultaneous fixed-excess power allocation

## Verdict and exact object

**PASS — ordinary mathematics, exact source binding, and the two prescribed local fixtures.** No correction to the frozen author packet is requested. This review covers the complete fixed-excess allocation theorem, including the prime-cofactor supply and its effective threshold. It is not a Lean receipt or a proof of nonnegativity of a complete catalogue coefficient.

The reviewer did not contribute to this theorem's construction, congruence rule, supply argument, or budget before freeze. Root and the math agent's derivation contributions remain disclosed in the author's Section 11. This is the independent noncontributor gate, separate from those contributions.

Reviewed objects:

| Object | SHA256 |
| --- | --- |
| `FIXED_EXCESS_POWER_ALLOCATION.md` (17,871 bytes) | `75f386ca801e965fff764314a29a01d60490639bb8924656c0a431d7725cba77` |
| Author `MANIFEST.json` | `cc08f8c5dbdf93d6b22350d5c39c7851c83aaeb15c9bab0f9e6df1c087711c0b` |
| `verify_generic_split_fixtures.py` | `22820cfcd3f150adc6845074ea3f6b098fdf661b1e936b2f129b879d4bd9ec79` |
| `GENERIC_SPLIT_FIXTURES.json` | `b49e0272eca86013e6fc9b716df503390f3f1a54b16656d6660b726ae646fa71` |

The source Git blob is `b47282cd4cdd4f1c1707afa5ae403892e11cbb03`. The three author file lengths, SHA256 hashes, and Git blob hashes match the manifest. Its four input snapshots also match their exact bytes and hashes: the previous donor proof `b25046c9…`, complete U/V accounting `f52e2a98…`, revised marked-one proof `32213c4e…`, and actual-cutoff compensation `1461be36…`. No newline normalization or frozen-source edit was performed.

## 1. Full normalization and unlabelled marking

The full model uses every prime through the target degree and every prime power in `n*Pi_n`, with normalizer `D_n=prod_(ell<=n)(1+1/ell)`. The squarefree average uses the same normalizer. For an even-length partition, its coefficient contribution is its normalized Ramanujan moment divided by the usual unlabelled denominator `z_mu`; no extra factor of two belongs here.

The balanced-semiprime identity in the source follows directly from the established conditional dilation formula. For `n=pq`, its four possible dilation indices are `1,p,q,pq`. The last has degree one and contributes zero. At prime indices, `e_p=h_p` and `e_q=h_q`. The forced prime `q` is inert at degree `p`, while `q/2<p<q` gives

\[
h_q[\{p\}]=h_q+\frac{p}{p+1}t_{q-p},
\qquad t_{q-p}=-W_{q-p+1}.
\]

Substitution yields exactly the author's equation (1). The marker `W` is the full marker including prime two. An odd-prime-only marker would require a different normalization and is not being substituted.

For a marked partition `mu` of `N=q-p+1`, removing one one gives `nu` with `z_mu=t*z_nu`, where `t=m_1(mu)`. Thus `beta_mu=M_N(mu)/z_nu` already includes all indistinguishable choices of the marked one. There is one source partition per unlabelled `mu`, not `t` separately allocated copies.

The total of `nu` is `q-p<p`. Its parts are therefore strictly less than `p`. Consequently `(p^2,p*nu)` has one unique `p^2`, gcd exactly `p`, degree `pq`, and the same even length `s`. These facts validate both the inverse source map and the isolated prime-power correction.

## 2. Source formula, negative sources, and the length-two boundary

For a source containing a one, every nonsquarefree local branch vanishes. Its squarefree normalized factors are exactly

\[
J_\ell(j)=\frac{\ell+(-1)^j(\ell-1)^j}{\ell+1}.
\]

An odd-prime factor is positive at even `j` and at `j=1`, negative at odd `j>=3`, and never zero. The factor at two is positive. In this odd-degree, even-length setting its incidence count is odd, so it is specifically `1/3`; that factor remains in all moments.

Under the source lift, the prime `p` squarefree factor becomes `S_s/(p+1)`, where `S_s=p+(p-1)^s`. The denominator is `p^(s+1)*z_nu`. At `p^2`, the Ramanujan factors are `p(p-1)` on `p^2` and `-p` on every other lifted part. Since `s-1` is odd, their product, after the divisor weight and prime normalizer, is

\[
-\frac{(p-1)p^{s-1}}{p+1}.
\]

No other nonsquarefree branch survives: the source gcd is `p`, and `p^3` is not present in the modulus `pq*Pi_(pq)`. This proves the exact squarefree source, actual source, and difference formulas (4)--(6).

For `s>=4`, the actual local numerator is

\[
p-(p-1)\bigl(p^{s-1}-(p-1)^{s-1}\bigr)<0,
\]

because the difference is at least `3(p-1)^2`. Also `(p+1)S_s/p^(s+1)<1`; it decreases with `s`, and the direct `s=4` polynomial check is positive for `p>=3`. Therefore a negative `beta_mu` has both a positive actual lift and `s_mu>L_mu`. The latter uses the reversal caused by multiplying the ratio less than one by a negative `L_mu`. No donor or positivity assumption on an entire marked component is needed for such a source.

At length two the only marked partition is `(1,k)` with even `k=q-p>=2`. Its marked weight is

\[
\beta_{(1,k)}=\frac1{k\prod_{\ell\mid k}(\ell+1)}>0.
\]

The identity `(p+1)(p^2-p+1)=p^3+1` gives precisely

\[
s-L=L/p^3>0,
\qquad w_{pq}(p^2,pk)=(p+1)L/p^3>0.
\]

The first comparison uses the squarefree lift. It must not be replaced by the generally much smaller actual lift. This complete length-two boundary needs neither a second one nor a large-prime threshold.

## 3. Generic split and local sign control

For excess `delta=N-s<=D`, every nonone part is at most `M=D+1`, and there are at most `D` nonone parts. If `t>=2`, choosing `b=1` leaves multiplicity `m=t-1`; if `t=1`, the smallest nonone part is a valid deterministic choice, with `b<=M` and `m>=1`.

Replacing `p^2,pb` by `pa,p(p-a),ba,b(p-a)` preserves total degree and adds two parts. When `M<a<p/2` and `p-a>M`, precisely two resulting parts are not divisible by `p`. Their gcd is `b`; the whole donor gcd is one because `gcd(pa,p(p-a))=p` and neither non-`p` part is divisible by `p`. All actual higher-power contributions thus vanish for this donor.

For an odd prime other than `p`, independently counting the removed and new parts gives

\[
j'=j+2\epsilon\quad(\ell\nmid b),
\qquad j'=j+1+\epsilon\quad(\ell\mid b),
\]

where `epsilon` indicates divisibility of `a(p-a)`. Coprimality of `a,p-a` makes it a zero-or-one indicator. At two the net gain is exactly two, including when `b` is even. At `p` there are exactly `s` divisible parts, so its factor agrees with the squarefree source.

For background odd primes the chosen residues are sufficient. Since `p>M`, `2p` is neither zero nor `p` modulo any such prime. Thus it forces `epsilon=0`. The zero residue forces `epsilon=1` exactly in the selected cases. The only transition involving a single original incidence is `1->2`, with ratio `ell^2-ell+1>0`; the dangerous `1->3` transition is excluded. Counts at other background primes either stay fixed or change by two without changing their signs.

For even `j`, cross-multiplication in the claimed factor inequality gives

\[
\ell\bigl((\ell-1)^2-1\bigr)\bigl((\ell-1)^j-1\bigr)\ge0.
\]

For odd `j>=3`, the ratio of the two negative factors is strictly greater than `(ell-1)^2`, and hence than `J_ell(2)`. This proves the stated `K(a)K(p-a)` lower bound, including when the chosen residue class is nonunit and `a` shares a background prime with `b`. New odd prime factors start at count zero and contribute exactly `J_ell(2)`.

## 4. Multiplicities and recovery

The lower bounds on `a,p-a` exclude collisions of the new `p` multiples with every retained `p` multiple, since their reduced parts are at most `M`. The two new `p` multiples are distinct, the two non-`p` parts are distinct, and no non-`p` part can collide with a `p` multiple. This remains true if a non-`p` part exceeds `p` numerically.

Writing `nu-b` for removal of one occurrence gives

\[
z_\nu=bm\,z_{\nu-b},\qquad
z_\lambda=p^{s+1}z_\nu,\qquad
z_\rho=p^s b^2a^2(p-a)^2z_{\nu-b}.
\]

Their quotient is exactly the author's `pm/[b*a^2*(p-a)^2]`. No missing multiplicity or factorial remains. Since `p-a<p`, the strict final inequality in (16) also has the correct direction.

Recovery is unambiguous: select the two parts not divisible by `p`, take their gcd to recover `b`, divide by `b`, and take the smaller quotient to recover `a`. Remove those two parts and one occurrence each of `pa,p(p-a)`; divide the rest by `p`, then restore `1,b`. This recovers `mu`, including its multiplicities. The map is injective across all source profiles and parameters, even when the same parameter set is used for many profiles.

Sources have gcd `p`, donors have gcd one, and source recovery uses the unique `p^2`. Thus neither source-source nor source-donor reuse occurs. All parts that could be upper-half primes are excluded: large displayed products are composite, while any possibly prime part is at most `p<pq/2`. The construction is disjoint from the earlier upper-half-prime-part allocation.

## 5. Uniform finite supply, without primes in progressions

This is a symbolic finite supply argument, not an assumed supply of primes in a specified residue class. Set `B=prod_(odd ell<=M)ell`, `C=M(2D+1)`, and `L=max(B,M,5)` as in the source. For every prime `ell>L`, multiplication by `ell` is invertible modulo `B`, even if the target residue `u` is nonunit. There is exactly one representative `c_ell` in `1,...,B` with `c_ell*ell=u mod B`. The convention for `B=1` is consistent.

Distinct primes larger than `B` give distinct products `a_ell=c_ell*ell`: otherwise one such prime would divide the other multiplier, which is at most `B`. At `p>=2BX+1`, all these parameters obey the required inequalities simultaneously. No congruence condition on the large prime itself is needed.

The local weight satisfies `K(a_ell)>=J_ell(2)>=ell-2`. Therefore the displayed weighted supply is bounded below by

\[
\frac1{B^2}\sum_{L<\ell\le X}
\left(\frac1\ell-\frac2{\ell^2}\right).
\]

The finite Euler product over primes at most `X` expands over integers with only those prime factors, and therefore dominates the harmonic sum through `X`. Thus its logarithm is at least `log log(X+1)`. Its logarithmic terms of order at least two satisfy

\[
\sum_{\ell\le X}\sum_{j\ge2}\frac1{j\ell^j}
\le\sum_{m\ge2}\frac1{2m(m-1)}=\frac12.
\]

Removing primes at most `L` costs at most `sum_(m=2)^L 1/m<=log L`. The quadratic tail costs at most `2/L`, by comparison with the integral of `t^(-2)` from `L` to infinity. These give exactly the lower bound in Section 6. Since `L>=5`, condition (17) leaves a strictly positive margin over `B^2*C`.

This proves a finite supply for every required residue class and every profile. The threshold depends only on the fixed integer `D`. It does not depend on the number of ones or on enumerating the partitions at the later target degree. Neither an arithmetic-progression prime theorem nor a gigantic computed table is used. The stated iterated-exponential choice is sufficient; no threshold integer was materialized for this review.

## 6. Payment, signs, and quantifiers

The inherited loss bound is applicable because `s` is even and `N` is odd, so `s<=N-1=q-p<p`. Its endpoint proof in the unchanged earlier donor packet was inspected again. Convexity is used in the valid direction: a convex function lies below the chord joining two negative endpoint bounds. The estimates at `s=4` and `s=p-1`, the strict inequalities, and the `p>=23` threshold are unchanged and sufficient.

For `t>=2`, the multiplicity budget is

\[
\frac{b(2s-3)}m
=2+\frac{2v-1}{t-1}\le2D+1\le C.
\]

For `t=1`, `s-1<=D`, and the bound is at most `M(2D-1)<C`. Combining these with the strict finite supply and the denominator lower bound gives (22) for every positive source. The actual positive-source block then exceeds `L_mu/p^2>0`.

Negative sources require separate treatment, and the paper gives it correctly: their squarefree reservoir comparison follows from `s_mu>L_mu`, while their actual corrected value is positive directly from the local numerator. One cannot infer actual positivity merely from the aggregate reservoir inequality when the marked budget is signed; the source-by-source argument avoids that mistake. Length two gives a strict positive contribution even if the higher-length collection is empty.

Summing over the injective allocations proves (23) for the entire bounded-excess collection, without assuming positivity of any complete `W_(s,N)`. The signed squarefree reservoir is a literal subset of the squarefree partition expansion, not an extra independent summand added on top of it.

For each fixed even gap `k>=2`, choosing `D=max(1,k-3)` covers every even marked length at least four; length two is already complete. The threshold also exceeds `k`, so any pair `q=p+k` at that threshold is balanced. The resulting payment covers the full `W_(k+1)/(p+1)^2` for every eligible pair. It does **not** assert that a fixed gap occurs infinitely often, give a useful small uniform numerical cutoff, or cover all growing gaps with one fixed `D`.

The exact remaining decomposition (25) is correct. Only the reservoir-minus-loss term is proved positive. The complementary squarefree sum and general prime-index means retain unproved signs in this work. Replacing the reservoir by an actual corrected block as an additional term would double-count matching pieces of `e_q`; the source explicitly excludes that operation.

## 7. Independent bounded arithmetic

`COORDINATOR_verify_fixed_excess.py` does not import or run the author's checker. It uses closed squarefree incidence products, proves applicability to the full donor moment through gcd-one vanishing, and separately evaluates the exact unlabelled denominators and the surviving source power correction. Primes not dividing any part have normalized factor one, so omitting their explicit multiplication does not omit required cutoff contributions.

Both prescribed fixtures at `p=13,q=19` were reproduced:

| Marked source | Donor moment | Moment ratio to squarefree source | Denominator ratio | Contribution ratio |
| --- | --- | --- | --- | --- |
| `(1,1,2,3)`, unrestricted `b=1,a=6` | `-4461035/1344` | `-215/8` | `13/1764` | `-2795/14112` |
| `(1,2,2,2)`, `b=2,a=5` | `20749/12` | `7/2` | `39/3200` | `273/6400` |

The first has the prohibited prime-three `1->3` transition and violates the required CRT residue. The second satisfies the relevant residue, has non-`p` parts `10,16`, and is recovered using divisibility rather than numerical size. The replay also checks the source correction identity for both profiles. These are exact local checks, not a calculation of `e_247`, a payment claim at `p=13`, or evidence from which the uniform theorem is extrapolated.

Independent checker SHA256: `0c160926a1a42b0705ed7c840528d360be723be817233561f9046d78b8dce337`.

Independent result `COORDINATOR_FIXED_EXCESS_REPLAY.json` SHA256: `caa76e502743fd78646b792df078f4374e80984ab7b137adbfff3cae48d80bf6`.

## Final scope

The reviewed result is a simultaneous finite allocation for each fixed excess bound, with a complete fixed-gap marked-loss corollary and an unconditional length-two boundary. Both reservoir payment and actual block positivity are justified, with their distinct accounting preserved. The work does not prove the full coefficient sign, fixed-gap infinitude, a uniform all-gap allocation, a Lean theorem, or a historical novelty claim. No author files, remote repositories, worker state, automation, or native checks were changed by this review.
