# Independent review of the entrywise quarter obstruction

**Verdict: PASS for the frozen ordinary mathematical deduction and its stated scope. No correction requested.**

Reviewer: `/root/coordinator_adapter`. I did not contribute to this packet's derivation before its freeze. Root's prior structural conversion check is explicitly disclosed as contributory and is not counted as this review. The existing independent replay of the parent `(4,102)` certificate is a separate, earlier gate.

Reviewed source: `ENTRYWISE_QUARTER_OBSTRUCTION.md`, SHA-256 `e074dc255a2356eb92e1946b24fd0450afb7a12ac52020f477b487cfee96cff5`. Author manifest: `b6e4cbafbb4585278b65b37342b15383889f45681a853802eec5bdfd58c7d00f`. I read the complete new source, its scalar checker and result, the parent full-power kernel proof, and the parent's independent review/replay. The separate checker in this directory hash-binds all three author files and four parent inputs, starts from the independently replayed S and T, and performs rational arithmetic only. It imports and runs no coefficient engine.

## 1. Cutoff and prime-power normalization

The new A kernel is the parent kernel restricted to odd primes and odd dilation divisors. For `(1,51)`, the gcd is one. For `(2,102)`, the gcd is two and its only odd divisor is one. Thus neither entry has an omitted nonzero odd prime-power dilation. This is a statement about the exact divisor formula, not an approximation by a squarefree model.

The squarefree identity `R_(dp)(x)=R_d(x)/R_d(x^p)` implies that adjoining an unselected prime p changes no coefficient of G below p. Therefore primes above 51 are inert for the lower entry, and primes above 102 are inert for the upper one. The extra prime 103 retained by the old cutoff-106 certificate averages out exactly, including its normalizing factor. The reported odd-prime set through 102 is complete. The two entries can consequently be interpreted using the actual degree-52 and degree-104 cutoffs; allowable higher powers contribute zero because their odd dilation cannot divide the relevant gcd. No incomplete fixed-modulus tail is being used.

## 2. Short coefficients and the forced-prime factor

For an odd squarefree core, the only prime active through degree four is three. The base half-power difference is

\[
G_1=-x(1-x)^{-1/2}.
\]

Its coefficients at degrees one, two, and four are `-1`, `-1/2`, and `-5/16`. Including three changes G modulo degree five by

\[
\frac{x^3}{2}\bigl((1-x)^{1/2}+(1-x)^{-1/2}\bigr).
\]

The bracket's degree-one coefficient is zero. Hence all three short coefficients are independent of the odd core, exactly as used in the report.

For an odd squarefree d, `R_(2d)=R_d(-x)^(-1)` gives `G_(2d)=-G_d(-x)`. Thus `g_k(2d)=(-1)^(k+1)g_k(d)`. Both indices in the old squarefree term S are even, so its product is unchanged by including two. Therefore

\[
S=-\frac5{16}\mathbb E_{\rm odd}g_{102},\qquad
A_{2,102}=-\frac12\mathbb E_{\rm odd}g_{102}=\frac85S.
\]

In the old a=2 contribution T, the exact factors are the dilation weight `1/2`, probability `1/3` that two is present, and `g_2(2d)=+1/2`. Degree 51 is odd, so its coefficient keeps its sign. Consequently

\[
T=\frac12\cdot\frac13\cdot\frac12\mathbb E_{\rm odd}g_{51}
=\frac1{12}\mathbb E_{\rm odd}g_{51},\qquad A_{1,51}=-12T.
\]

In particular, conditioning on the forced prime does not renormalize away its probability.

## 3. Exact scalar conclusions

The independent rational check reproduces the literal negative fraction printed in equation (1):

\[
\frac85S+3T
=-\frac{2468372886874160914872977199488486448801800134888051335749279776926679}
{8772283007778131352823139636742473566159054123974495506287948283353497600}<0.
\]

It also reproduces both positive A entries, the positive adjacent unequal-valuation defect `S+3T/2`, both positive completed entries, and the strict ratio interval `2/5 < a_102/a_51 < 1/2`.

The completion signs are correct. For `(2,102)`, division by two gives two odd indices, so

\[
\Gamma_{2,102}=A_{2,102}+A_{1,51}/6=8S/5-2T>0.
\]

For `(4,102)`, division by two gives `(2,51)`, whose sum is odd, so

\[
\Gamma_{4,102}=A_{4,102}-A_{2,51}/6=S+T>0.
\]

Here `A_(4,102)=S` and `A_(2,51)=-6T`, since both gcds have no nontrivial odd divisor. This also verifies the neighboring quarter defect without computing another series coefficient.

## 4. General tower criterion

I independently derived the tower formulas from the full prime-two aggregation, rather than checking only a finite number of tower heights. Write the indices as `2^t u, 2^t v` with at least one of u,v odd, and set `c_k=A_(2^k u,2^k v)`.

If u and v are odd, every exponent determining a completion sign is even. Reindexing the finite dilation sum gives

\[
\Gamma_{2^tu,2^tv}=c_t+\frac13\sum_{k=0}^{t-1}2^{k-t}c_k
\quad(t\ge1),\qquad \Gamma_{u,v}=c_0.
\]

Every weight is positive. Under the separate assumption that all A entries are nonnegative, these equal-valuation towers require no quarter inequality.

If exactly one of u,v is even, the final divided pair has odd sum and every earlier divided pair has even sum. Hence only the c0 term carries a minus sign:

\[
\Gamma_{2^tu,2^tv}
=c_t+\frac13\sum_{k=1}^{t-1}2^{k-t}c_k-\frac{c_0}{3\,2^t}
\quad(t\ge1),\qquad \Gamma_{u,v}=c_0/3.
\]

Multiplication by the strictly positive denominator `3*2^t` proves the claimed necessary and sufficient condition for each t>=1:

\[
3\,2^t c_t+\sum_{k=1}^{t-1}2^k c_k\ge c_0.
\]

The internal sum is empty at t=1, and the base t=0 is handled separately. No c0 term has been lost or double counted. With `B_t=Gamma_(2^tu,2^tv)-c_t/3`, subtraction of consecutive formulas gives exactly

\[
B_{t+1}=\frac12B_t+\frac23(c_{t+1}-c_t/4),\qquad B_0=0
\]

on an unequal-valuation tower. Thus nonnegative A entries plus the quarter condition at **every** unequal-valuation pair would suffice. Restricting that condition to literally mixed-parity pairs would only control the first tower step and is insufficient for the stated induction. The report makes this distinction correctly.

## 5. Scope and review limits

The deduction refutes the unrestricted entrywise quarter premise. Its witness lies on an equal-valuation tower, so it does not refute the restricted unequal-valuation premise. It supplies no negative A entry, no negative completed Gamma entry, and no negative full coefficient. The original sufficient implication remains valid even though its unrestricted hypothesis is now known to fail.

The exact tower budget is an identity-level reduction. Neither its satisfaction in general nor general A/Gamma/full-coefficient nonnegativity is proved here. This review approves ordinary mathematics and exact scalar accounting, not a Lean result, a new coefficient range, or a novelty claim. Frozen author and predecessor files were not changed; no remote action was performed.
