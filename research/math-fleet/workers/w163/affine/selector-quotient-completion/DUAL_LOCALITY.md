# Local selector deficiency and pivot-character concentration

Independent refinement of RESEARCH.md (7a45b1e598c12c0e3d15eed6d676133fc5a6c17e), same Erdős 161(i) research assignment. These are analytic consequences of elementary coding duality and the previous block cut-rank completion theorem; no originality claim.

## 1. Actual pivot-character concentration

In the quotient completion proof let

    h = max_{eta in E*/P} |{i : chi_i belongs to eta+P}|,

including the zero coset, where P is the span of the pivot characters. Every use of m=|P| in the H-block count and residual quotient-block count can be replaced by h. Indeed H is exactly the zero-coset group, and each K group is exactly one other coset. The averaged singleton inequality and Schur identity need no change. Consequently the same explicit construction yields

    rank C <= (10h+2)k,
    symplectic vertex loss <= (5h+1)k.                          (A)

This may be far smaller than the universal exponential bound. The useful parameter is the maximum local concentration of distinct labels in the affine translates of a pivot-character span, not the cardinality of that whole abstract span.

## 2. Exact short-check locality of the selector cut rank

Write E as a subspace of F_2^b after merging indistinguishable blocks, and retain k=max_{x in E} rank A[S_x,S_x^c]. Set

    D_loc = span{ z in E^perp : 0 < wt(z) <= 2k+2 },
    E_loc = D_loc^perp,
    s = dim D_loc.

Then E is contained in E_loc and the maximum code cut rank on E_loc is exactly k, despite deleting all dual constraints outside the span of short ones.

Proof. If some x in E_loc produces a cut of rank >=k+1, select an invertible (k+1)-by-(k+1) minor. Let U be the set of original blocks touched by its rows and columns, so |U|<=2k+2. The dual of the projection E|U consists precisely of restrictions to U of dual words supported in U (extend a functional on U by zero and use the defining orthogonality). Every such nonzero dual word has weight <=2k+2, so belongs to D_loc. Thus x|U annihilates every functional orthogonal to E|U and by finite-dimensional double-annihilator duality belongs to E|U. Choose y in E realizing x|U. Its code cut contains the same nonsingular minor, contradiction. The reverse inequality is immediate from E subset E_loc.

More generally, for a prescribed threshold r>=1, dropping all dual constraints except the span of dual words of weight <=2r preserves whether a rank-r cut exists. The same minor proof works, whether or not r=k+1. Hence long selector-code relations cannot by themselves prevent high-rank cuts. Any blocked nonsingular minor must admit a dual relation supported on its at most 2r original block labels whose restriction has odd dot product with the proposed cut. This converts the cut obstruction into a finite short-dual condition.

In particular, if the minimum nonzero dual weight exceeds 2k+2 (or the dual code is zero), then D_loc=0, E_loc is the entire selector space, and the maximum arbitrary cut rank is already k. The generation-26 full-cut completion theorem then gives rank <=2k min(k,B)+4k and symplectic vertex loss <=k min(k,B)+2k, independent of global deficiency. This regime is not confined to almost-full codes: take a direct sum of arbitrarily many disjoint long parity checks, each of weight at least 2k+3. Global deficiency grows with the number of checks but the short-check span is zero.

## 3. Linear dependence on local deficiency instead of global deficiency

Let T be any set of original block indices hitting the support of every nonzero dual word of weight <=2k+2, and let t=|T|. One can always take t<=s: choose an information set for D_loc, i.e. s coordinate columns on which projection of that s-dimensional space is injective. Such columns exist by row rank; every nonzero word in D_loc is nonzero somewhere on them.

Remove the blocks in T, leaving K. The dual of E|K is the shortened dual supported on K. It has no nonzero words of weight <=2k+2, by the hitting property. Thus the maximum arbitrary cut rank on A[K,K] is <=k, by the previous minor argument. Apply the full-cut symmetric completion from ca7efa4c763daca36e1c783f9b57b545591892ea on K: it has rank <=2k min(k,B)+4k, since that bound is nondecreasing in the maximum cut rank. Restore all off-diagonal blocks incident with T using a symmetric matrix supported on their rows and columns, zero on all original diagonal blocks. The singleton inequality (2) in RESEARCH.md gives each original off-diagonal block-row rank <=2k, so the incident matrix rank <=4kt. This yields

    rank C <= 2k min(k,B)+4k+4kt
           <= 2k min(k,B)+4k+4ks,                              (B)
    symplectic vertex loss <= k min(k,B)+2k+2kt.

Unlike the older global-deficiency estimate, (B) is linear in a short-relation hitting number (or short-dual span dimension), independent of the number of long parity checks. Use the smaller of (A) and (B). One can also enlarge E to E_loc without changing the observed rank budget before attempting a completion algorithm. The remaining difficult regime has both high local concentration and many dispersed short dual constraints. The general affine-family problem of extracting exact or approximate commuting idempotents is still separate.

## 4. Verification

The augmented audit source at cd823aad9d3dd96567e85700eecb44ea131cc1fc (blob aa81ab3f52666bafe6f1925d38965bde4b10feef) was executed twice, committed, read back byte-for-byte from the immutable SHA and executed once more. Exact matching stdout at 88171094c4d4844cbc2f228ead0c16a0412d373d (blob cde6b4c85fa2c526e678de68eddaacb43500d3e3). The full audit covered 474 matrices, 458 actual-concentration bounds, 282 local-dual cases, 1,803 short dual words, 3,418 arbitrary residual cuts after information-set deletion, and 3,418 cuts of enlarged codes. It also reran all earlier quotient checks and 1,990 alternating rank-drop checks. Twenty-three tested codes had no short dual constraints. Two explicit codes demonstrate strict local-vs-total deficiency reduction; one has positive local deficiency one and total deficiency two (labels 1,2,3 and 4,8,16,32,64,124, with independent dual relation lengths three and six, k=1). The other has a single length-seven relation and no short ones. Neither example relies on a vacuous zero-cut case.

No local Lean available. These tests verify finite computations, not the universal analytic theorem, and no new original upstream credit or stock root checker claim is made. All scope and priority restrictions in RESEARCH.md remain unchanged.
