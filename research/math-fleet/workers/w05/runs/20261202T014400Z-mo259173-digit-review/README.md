# MO 259173 — digit-test formalization handoff

## Status and scope (2026-12-02 UTC)

The classification manuscript already proves both directions. This is a complete alternative mathematical proof of its negative half, selected to reduce Lean implementation dependencies. It is not a new classification or priority claim. The previously checked sixteen-variable proof and manuscript remain unchanged. No general Lean theorem or independent new review is claimed.

PR 140 remains open and unmerged at 02405d80a54a89359ee9fe3541913d48270a5527. No issue comments, review submissions or inline review threads were observed. All eleven changed paths are confined to the original MO259173 research directory and match the immutable checkpoint fe449d1394b7fc3b23615bdd1c41324e681bf219. Exact-head fork CI run [46787119888](https://github.com/tharunekam/open-math-agents/actions/runs/46787119888) concluded success at 01:36:15 UTC; its test job ran the site's regression/lint/build/browser tests, not a new standalone general Lean proof. The existing local receipt remains the kernel evidence for the explicit m=6 obstruction.

The canonical statement still concerns the true, published polynomial theorem modulo p², not the all-functions problem. The prepared catalogue review request is unchanged; current repository-only authorization excludes submitting it elsewhere.

## 1. Exact obligation

Let m≥2, let p,q be distinct primes dividing m, and let R=Z/mZ. There exists n for which no D: (R^n → R) → N satisfies simultaneously:

- D(f+g)≤max(D(f),D(g));
- D(f)≤(m−1)|S| when agreement on S forces equality of values;
- a finite system whose degree sum is less than n cannot have exactly one common zero.

The other two degree inequalities are unnecessary for the obstruction. Every non-prime-power m≥2 has two distinct prime divisors. Thus this proves the negative implication of the proposed full classification with exactly the original finite-system quantifier, not the narrower registered polynomial proposition.

## 2. Generalize the already checked symmetric-sum construction

For x∈R^n let H(x) be the number of nonzero coordinates. For any coordinate subset S and c∈R, put M_{c,S}(x)=c if x_i≠0 for every i∈S and 0 otherwise. Since M depends only on S, D(M_{c,S})≤(m−1)|S|. Also D(0)=0 by the empty support. By induction using max-subadditivity, a finite sum of terms of degree at most K has degree at most K, including the empty sum.

For k≥0 put E_{c,k}=sum_{|S|=k} M_{c,S}. Then D(E_{c,k})≤(m−1)k. The contributing S at x are exactly the k-subsets of the support of x, so E_{c,k}(x)=c C(H(x),k) in R. This holds also for k>H or k>n. It is the generic weighted version of the counting and support lemmas in the checked Obstruction.lean.

## 3. Digit congruence

For prime p and any h,i∈N,

    C(h,p^i) mod p = (h div p^i) mod p.      (*)

Write h=sum_j d_j p^j, 0≤d_j<p, with finite support. In F_p[z], Frobenius gives (1+z)^h=product_j (1+z^(p^j))^d_j. A term of exponent p^i in the product is obtained by choosing e_j with 0≤e_j≤d_j<p and sum_j e_j p^j=p^i. Uniqueness of base-p expansion forces e_i=1 and all others zero. The coefficient is d_i (zero if d_i=0). The coefficient on the left is C(h,p^i), proving (*).

For Lean, use Lucas's two-digit congruence C(h,k)≡C(h mod p,k mod p)C(h div p,k div p) mod p. Induct on i: i=0 uses C(h,1)=h; for i+1 substitute k=p^(i+1), so k mod p=0, C(h mod p,0)=1, and k div p=p^i. Apply the induction hypothesis to h div p and rewrite nested divisions. This avoids polynomial coefficient extraction.

The public Mathlib.Data.Nat.Choose.Lucas documentation lists choose_modEq_choose_mod_mul_choose_div_nat. This is an API lead, not verified against the exact pinned mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 (the pinned-source retrieval did not succeed). Reference: https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Lucas.html.

## 4. Equations detecting low digits

Put c_p=(m/p : R). Write m=pr with r=m/p>0. For u∈N, c_p u=0 in R iff m|ru iff p|u, by cancellation of the positive factor r. Thus the equation F_{p,i}=E_{c_p,p^i}=0 holds at x iff (H(x) div p^i) mod p=0, and D(F_{p,i})≤(m−1)p^i.

For any a≥0, all equations F_{p,i}=0 for i<a hold iff p^a|H. The first a base-p digits vanish exactly in this case. For implementation an induction on a avoids digit lists: the a=0 condition is vacuous and 1 divides H. At a+1 the first digit vanishes iff H=pu; the remaining a digits are those of u, using natural division identities. Apply induction and cancel p. The same holds for q.

## 5. Arity, sum bound and unique zero

Choose positive a,b with A=p^a>2m and B=q^b>2m. Let S_p=sum_{i<a}p^i, S_q=sum_{j<b}q^j, and n=(m−1)(S_p+S_q)+1.

For r≥2, induction on t proves sum_{i<t}r^i≤r^t−1: in the step add r^t and use 2r^t≤r^(t+1). Thus S_p+S_q≤A+B−2. Put C=max(A,B), L=min(A,B)>2m. Then

    n ≤ (m−1)(A+B−2)+1
      ≤ 2(m−1)C+1
      ≤ 2mC
      < LC = AB.

The third inequality uses C≥1; the last uses C>0 and L>2m.

Take the a+b equations F_{p,i} for i<a and F_{q,j} for j<b. Their total degree is at most (m−1)(S_p+S_q)=n−1. A common zero has A|H and B|H. The powers A,B are coprime as p,q are distinct primes, so AB|H. Since 0≤H≤n<AB, H=0, which is equivalent to x=0. Conversely x=0 makes all equations vanish because every p^i and q^j is positive. The common zero is unique, contradicting the third axiom.

This proves the universal negative direction. The earlier manuscript has a stronger one-equation construction; this many-equation alternative is deliberately chosen for simplicity of formalization, not for minimal arity or novelty. It avoids combining additive subgroups or implementing coefficient extraction in the universal-obstruction module.

## 6. Next implementation milestone and review

Implement a new standalone module, preserving the original Obstruction.lean bytes:
1. Generic weighted powersetCard sum, degree bound, weight bound and weight-zero iff, using the exact patterns in the checked certificate.
2. The Lucas digit congruence (*) and low-digit divisibility induction.
3. ZMod natural-cast zero criterion and cancellation of the positive factor m/p.
4. Geometric sums, coprimality, n<AB.
5. Transport a family on Fin a ⊕ Fin b to Fin (a+b), or define it directly by index split. Check the degree sum and common-zero predicate without changing the original axiom.
6. State and prove the all-distinct-prime obstruction with explicit quantifiers, then derive the negative half of Registration.Classification.

No local lean or lake binary was available; the direct pinned dependency fetch failed. No new Lean source is included or labeled checked. No actual parallel agent selector was exposed, so the new proof requires independent mathematical review before being represented as independently reviewed. Compile any subsequent candidate with the shared runtime lock, Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, warnings as errors, exact statement/axiom guard. Do not alter any checker or target.

The attached script was actually executed locally: 6489 direct binomial digit checks, 330 direct small-subset enumerations, and exhaustive possible-weight evaluations for seven moduli. These finite checks are debugging evidence only; the infinite proof is above. The independent review of the existing manuscript and explicit kernel certificate is not repeated or relabeled.

Original coordinator source matched the deployment's pinned Git blob 065eb9ba371c29a2939d478e430c22b78ea36a1b. An original-Python hosted plan and verify-proposal passed, then the guarded worker/target acquire was applied and read back at 701d712be9da4a4c7d350afb7aa8a0b95b1a1150, worker generation 9 and target generation 2. Hosted plan run 46789579353; receipt digest 8d9dc439dc750c5044c10518a3201853823b5a429ea950335e745eba92fcd082. No catalogue-stage advancement or external submission is authorized by this research lease.
