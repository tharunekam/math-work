# Independent review: positive cross-support cubic payment

**PASS, with no correction required.** This review binds report SHA256 `3b6dbd466e1e92d30da83fdafdd9350ac7cb1190bfef557a706ea05f51ea2c1c` and manifest `c4935cc78115c1f0b8d9dfb828fb80f2b69bc628de108f15c4d5c5acc75a97f3`.

Reviewer: **github_triage**, an independent noncontributor to this theorem and derivation. The root/author contributions remain disclosed. All author files and frozen input identities were checked without modification.

## Generic funding criterion

For every stated odd squarefree negative-Möbius source, the pure leading cubic term is exactly
\[
-B_sx^{3s},\qquad B_s=s\varphi(s)\rho(s)^3/24<1/(24s).
\]
The last inequality follows prime by prime, so it covers composite sources as well as primes.

The donor formula retains shared prime divisors and all prime powers through the exact identity \(\rho(eu)=\rho(e)\rho_{\mathrm{off},e}(u)\). Using \(h_1/4=1/8\), the selected coefficient is
\[
D_{s,e}=f(e)S_K(e)/(8e).
\]
Thus \(KS_K(e)f(e)\ge1\) gives
\[
D_{s,e}\ge1/[8(3s-1)]>1/(24s)>B_s.
\]
The off-diagonal ordered pairs and the single diagonal pair are correctly counted. The selected donor differs from the source, and only its positive variance contribution is used.

## Certified families and the one exception

The factor-2 and factor-4 proofs correctly use that every donor prime is at least five. The monotone bounds for one or two distinct prime factors establish the required thresholds. The remaining factor-4 possibilities \(e=35,55,65\) give, respectively, source47, a noninteger source, and source87 with positive Möbius sign. The case split is complete.

At degree141, direct support coefficients independently give
\[
D_{47,35}=175/221184,\qquad
D_{47,7}=7/16384,\qquad
B_{47}=1081/1327104.
\]
Their strict surplus is \(67/165888\). The two extra ordered pairs are exactly \((28,112)\) and \((112,28)\); all selected terms are distinct labelled variance terms and remain at the same output degree.

The factor-8 condition forces prime \(e\equiv1\pmod3\), hence \(e=7\) or \(e\ge13\). For the latter case, \(S_8=733/5040\) and the uniform criterion lower bound is \(123877/123480>1\). For \(e=7\), the endpoint pairs alone give \(7/4>1\). Excluding \(e=1\) is necessary and correctly stated.

## No double spending or cutoff change

Because \(e\) is odd, the three displayed powers \(K=2,4,8\) are the exact powers of two dividing \(3s-1\); a source cannot enter two of these families. Distinct sources have distinct output degrees \(3s\). The exceptional source47 uses two different supports. Reusing a support at another output degree therefore does not reuse a labelled coefficient of the variance expansion.

For each source, allocating the fraction \(B_s/D_s\in(0,1)\) of its selected positive terms pays exactly its loss and leaves a positive surplus. Every coefficient contains finitely many supports, and at most one selected source has that output degree. This proves the stated coefficientwise inequality for \(Q\), and consequently for \(P=A_0+Q\).

For any selected source, a finite cutoff \(N\ge3s\) already contains every donor support and pair index used in the proof. All relevant primes and prime-power contributions are retained. No infinite random integer or signed analytic interchange is introduced. The prime-two first-row multiplier is one at these odd funded degrees.

## Independent check and remaining scope

The accompanying compact check uses closed ordered-pair arithmetic, direct \(F_{35}\) and \(F_7\) coefficients at the single declared source47, and an independent exact two-state third moment. It reproduces every displayed criterion constant and the exceptional surplus. It does not import or run the author checker, compute a complete first-row value, scan coefficient indices, or execute Lean.

**Accepted:** the complete positive variance term funds the selected leading cubic losses with disjoint exact-degree allocations.

**Still unproved:** the sign of the remaining centered series after those losses are removed. The theorem does not pay every cubic monomial, all source supports, or the mixed higher terms. It makes no full first-row/catalogue sign, density, infinitude, or novelty claim.
