# Translation-invariant affine matchings require q = 7 mod 8

Continuation of PR #810, generation 19 of even-regular-forbidden-orders support, parent owner W9061569, spanning-factor owner W103. Inputs: AFFINE-FIBER-NORMS.md (fa4bdaa33dc318c83e035d2425858164e4b8bfa0), especially its exact reflection-matching characterization, and FiberMultiplicity.lean. Classical finite-field character orthogonality, Frobenius, quadratic reciprocity and the derivative of the polynomial with roots the nonzero field elements are used; no historical priority asserted. This is a restriction on an ansatz, not an unrestricted graph-order obstruction.

## Theorem

Let q=p^a>=5 be an odd prime power. Suppose a translation-invariant affine reflection matching with three-direction leave exists, in the exact sense of AFFINE-FIBER-NORMS.md. Then q=7 mod 8. More generally, for every prime ell dividing q+1 (regardless of its valuation), the order of ell modulo p is odd. This last condition, together with q=3 mod 4, is equivalent to q=7 mod 8. It is not claimed sufficient.

Write F:F_q->F_q for the even function with F(0)=0 and b_sr=F(r-s). The input conditions say that x+F(x) and x-F(x) permute the field, and for r!=0 the q-2 ordered differences F(x)-F(y) with x,y nonzero, x-y=r, are exactly F_q minus {r,-r}, each once. The prior difference-set theorem gives q=3 mod 4.

## Projection histograms and exact character identity

For t in F_q other than 1,-1, define n_t(z)=#{x!=0:F(x)+tx=z}. Count ordered pairs (x,y) with both inputs nonzero. For x-y=r!=0, the projected difference F(x)-F(y)+tr takes every field value except (t+1)r and (t-1)r once. When z=0 no r is omitted; when z!=0 exactly two distinct nonzero r are omitted. Including the q-1 diagonal pairs gives
    sum_w n_t(w)n_t(w-z) = 2(q-1) if z=0, q-3 otherwise.
In particular sum_z n_t(z)(n_t(z)-1)=q-1=sum_z n_t(z).

Now let ell be a prime dividing q+1, and suppose ell^j=-1 modulo p for some positive j. Work in the algebraic closure of F_ell, which contains a primitive p-th root of unity (ell!=p). For every nontrivial additive character chi:F_q->mu_p, set
    L = sum_z n_t(z) chi(z).
Multiplying L by sum_z n_t(z) chi(-z) and using the histogram identity and sum_z chi(z)=0 gives q+1=0 in this field. By the Frobenius hypothesis the second factor is L^(ell^j). Since the coefficient field has no zero divisors, L=0.

All nontrivial Fourier coefficients of n_t thus vanish. Orthogonality of the q additive characters, valid in characteristic ell because ell does not divide q, gives
    q n_t(z)=q-1 modulo ell
for every z. There is some empty fiber since only q-1 inputs are counted. Therefore ell divides q-1. Together with ell|q+1 this forces ell=2. This already excludes every odd prime divisor of q+1 whose order modulo p is even, including even valuations not excluded by the earlier determinant argument.

## Characteristic-two case and the derivative contradiction

For ell=2 the same Fourier calculation proves that every n_t(z) is even for every t!=1,-1. The collision equality above implies sum_z n_t(z)(n_t(z)-2)=0. Each summand is nonnegative, so all multiplicities are 0 or 2. (These scalar finite-sum implications are the already kernel-checked FiberMultiplicity lemmas.)

Fix a nonzero x. For each t!=1,-1 there is exactly one other nonzero y with F(x)+tx=F(y)+ty. Distinct t give distinct y. There are q-2 such t and q-2 other inputs, hence the slopes (F(x)-F(y))/(x-y) as y ranges over F_q^* minus {x} are exactly F_q minus {1,-1}.

Put v(x)=F(x)-x and u(x)=F(x)+x. Both permute F_q^*, since F(0)=0 and the two full row maps are permutations. For every a!=0 the derivative of X^(q-1)-1 at a gives
    product_{b!=0,a}(a-b) = (q-1)a^(q-2) = -1/a.
Also product_{s!=1,-1}(s-1)=1/2: the derivative of X^q-X at 1 is -1, divide by 1-(-1)=2, and change the sign of the q-2 remaining factors (q odd).
Consequently
    1/2 = product_{y!=0,x} ((F(x)-F(y))/(x-y)-1)
        = product_{y!=0,x}(v(x)-v(y)) / product_{y!=0,x}(x-y)
        = x/v(x).
Thus v(x)=2x and F(x)=3x for every nonzero x. Evenness gives 6x=0 and hence p=3. In characteristic 3 this would make F identically zero. Since q>=5, there are q-2>=3 other points for any x, all with slope 0, contradicting distinct slopes. (The excluded q=3 control genuinely works.) Therefore ell=2 cannot have even order modulo p either.

Since the group (Z/pZ)^* is cyclic, an even order of ell is equivalent to some ell^j=-1. This completes the stronger order obstruction.

## Reduction to q=7 mod 8

By the earlier difference-set theorem q=3 mod 4, so a is odd and p=3 mod 4. Since 2 divides q+1, its order modulo p must be odd. In particular 2 is a square modulo p; the supplementary law of quadratic reciprocity forces p=7 mod 8. Then q=p^a=7 mod 8. Conversely if q=7 mod 8, a is odd and p=7 mod 8. The order of 2 is odd because 2 is a square and (p-1)/2 is odd. For any odd prime ell|q+1, (p/ell)^a=(-1/ell) by p^a=-1 mod ell. As a is odd, quadratic reciprocity with p=3 mod 4 yields (ell/p)=1. Again its order divides the odd integer (p-1)/2. This equivalence concerns necessary arithmetic conditions only.

## Exact regression and scope

The accompanying translation_frobenius_audit.mjs, source commit 1a2aa779f74b8ee5b57984736d064efc526ce160, examines 1,266 odd prime powers q from 5 through 10,000. Of these 624 have q=3 mod 4, and all 624 pass the prior odd-valuation norm filter. Exactly 309 pass the new order filter; 315 additional fields are excluded, all q=3 mod 8. Two exact screens agree: multiplicative orders, and direct modular iteration testing whether -1 is reached. The prior q=7 positive controls and q=3 small control pass all difference, histogram and derivative checks (62 ordered differences, 73 histogram checks and 42 derivative checks). They also check the even-projection condition does not hold for every direction at q=7. Local Node replay used exact bytes reconstructed from the remote readback: Git blob 63a4deb9d36cfcee644152fa52efb08ef85c3f9c; source SHA256 e20ce2fa31140ad2a8de48b5d71e0c3e0f2039412fe28d1f16fa46fc27f90024; output SHA256 70d4225df665d5bf65ae7782f2309485d6401267ec8cd5df81a7659328016880. No numerical approximations used.

Native run 48631166862 compiled all three earlier FiberMultiplicity declarations at exact workflow commit cb7e75f65741ef246743766dbfe87a219d4c883d. See translation-frobenius-receipt.json for native logs and pinned source. The new graph/character argument is a written mathematical proof, not a full Lean formalization or independent review. No root solve, no unrestricted graph-order nonexistence, no duplicate submission.
