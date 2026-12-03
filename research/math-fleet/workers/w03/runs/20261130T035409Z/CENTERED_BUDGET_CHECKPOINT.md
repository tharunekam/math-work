# Centered first-row budget: reviewed checkpoint

This checkpoint adds a universal positive-variance decomposition and a
bounded obstruction to mean-log majorization for A086811. The new
ordinary mathematics and exact arithmetic have passed independent
review. **General first-row positivity and the full catalogue sign
remain unproved by this work.** No new native Lean result is claimed.

## Mathematical result

Use the complete odd-prime law from the existing first-row packet:
each odd prime \(p\le N\) is selected with probability \(1/(p+1)\),
all series are truncated after degree \(N\), and
\(L_D=-\log R_D\). Put
\[
\rho(k)=\prod_{\substack{p\mid k\\p\ {\rm odd}}}(p+1)^{-1},
\quad W_p=p-p(p+1)I_p,\quad
F_e(x)=\sum_{\substack{1\le k\le N\\e\mid k}}\frac{\rho(k)}k x^k .
\]
For squarefree odd \(e\), let \(W_e=\prod_{p\mid e}W_p\). The reviewed
identities are
\[
L_D=\sum_eW_eF_e,\qquad
\ell:=\mathbb E L_D=F_1,\qquad
V:=\mathbb E(L_D-\ell)^2=\sum_{e>1}e^3F_e^2.
\]
Thus the **whole variance series is evaluated and coefficientwise
nonnegative**, including every mixed-prime term. There is no
factorization of correlated coefficients into products of means.
All relevant primes and logarithmic multiples are retained; the
completed first row has no omitted higher-power dilation because
\(\gcd(1,n)=1\).

The actual first-row series decomposes exactly as
\[
a=P+T,\qquad
P=2\sinh(\ell/2)+\frac14\sinh(\ell/2)V.
\]
The coefficients of \(P\) are positive. The remainder \(T\) consists
of centered moments of orders at least three. The exact remaining
condition is \(T_n\ge-P_n\) for every \(n\ge9\); it is not proved.
The expansion uses centered moments, with no claim about signs of
higher moments or cumulants.

At the actual degree-nine cutoff, the independent computation gives
\[
a_9=\frac{4753}{98304}>0,\qquad
[x^9]\,2\sinh(\ell/2)=\frac{4849}{98304},\qquad
a_9-[x^9]\,2\sinh(\ell/2)=-\frac1{1024}.
\]
The variance contribution at that degree is \(3/1024\); the third
centered contribution is \(-1/256\). This refutes the proposed
coefficientwise mean-log lower bound while leaving the actual entry
positive. The full prime-two completion has multiplier one at degree
nine. Separately, the scalar
\(\operatorname{Var}(Y_{15})=3527/576\) verifies a mixed-prime term;
it is not a new degree-15 first-row computation.

The author checker uses eight odd-prime states at degree nine and
four states for that scalar. The independent replay constructs
literal Euler products, algebraic square roots and inverses, and
checks eight additional prime-two states. Neither is a range scan.

See the [proof](nonnegativity/first-row-budget-continuation/FIRST_ROW_CENTERED_BUDGET.md)
and [independent review](nonnegativity/first-row-budget-continuation/independent_review/INTEGRALITY_CENTERED_BUDGET_REVIEW.md).
The frozen proof SHA256 is
aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd;
the independent review JSON SHA256 is
c77c76372cbc3ff6ca96e22b49351cc67e1bbcf09d3d08f614638ed415bb1bdb.

Root suggested the mean-log avenue and checked the degree-nine scalar
derivation before freezing; those are contributions, not independent
approval. The independent reviewer authored prior input packets but
did not contribute to the new expansion, variance proof, centered
budget, or degree-nine derivation. Its disclosed review scope covers
the new derivation and its integration with the already reviewed
inputs. The author manifest's freeze-time pending-review label is
preserved; the separately frozen review records the subsequent PASS.

## Timestamped peer observation

The two files under
[peer-receipts/status-20261130T102538Z/](peer-receipts/status-20261130T102538Z/TRIAGE_PEER_STATUS_20261130T102538Z.md)
preserve the bounded observation from 10:25:38 through 10:28:41 UTC
on 2026-11-30. They are historical status evidence, not a new live
status check.

At that observation, w10 had retained 54 accepted helper pairs,
consumed the failed eight-pair batch, and queued a reviewed replacement;
a separate six-pair certificate request was pending. Neither pending
request receives acceptance credit. W07's published STATE still
referenced the older replay and did not acknowledge the later accepted
w03 repair; this says nothing about awareness elsewhere. Main had
merged the specifically scoped Green14 endpoint PR #115. The snapshot
did not independently re-audit that PR's native artifact or claim
closure of its parent problem.

## Reproduction and publication boundary

The three prerequisite reports already reside in the same run at
commit ba4263f8b6f62e4aa282eea5d1dae911552b88c9. They are not
recopied. The existing sibling directory layout is preserved.
From nonnegativity/first-row-budget-continuation/, run:

~~~sh
python3 -B verify_centered_first_row.py
python3 -B independent_review/INTEGRALITY_direct_degree9.py \
  --source FIRST_ROW_CENTERED_BUDGET.md \
  --source-sha256 aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd \
  --manifest MANIFEST.json \
  --manifest-sha256 43b22f467b807bb8f5341146f5d2d45796256a0cc6464ad4186ed870a6efd095
~~~

This additive packet preserves nine mathematical source/review files,
the two exact peer snapshots, and this summary. Its local manifest
index binds every destination, byte count, SHA256 and Git blob;
the dependency index binds the three existing inputs. No source,
runtime, STATE, lease, or run manifest was changed by staging. Root
owns the publication merge and any separate control-adapter metadata.
