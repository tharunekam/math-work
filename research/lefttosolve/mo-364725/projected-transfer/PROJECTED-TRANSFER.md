# Projected signed supports and all-minor obstructions for exact physical transfer

Generation 12, run mo364725-resume-20261206t0705z. Pinned predecessor 414d2f8b9a65409629d4dda2a32298cde55893e6; atomic reclaim cde6910adf879808b5e0e9b9d84a0169c765a689. Restricted mathematical strengthening, not an unrestricted MO-364725 solution.

## 1. A support-pattern capacity bound over every prime

Let N be any integral matrix with entries and all two-minors in {-1,0,1}. Fix ANY prime p and write k=rank_Fp(N). Select k physical rows spanning the row space over F_p. A nonzero integral column has nonempty support on those selected rows: a column vanishing there vanishes modulo p on all rows, which for ternary integral entries implies that it is zero.

Two columns with identical support on the selected rows agree there up to a single overall sign. If the support is nonempty, fix a shared nonzero pivot row. The two-minor bound forces every cross product with that pivot to agree: on shared nonzero positions the difference is 0 or ±2, and at shared zero positions both products vanish. Empty support is immediate. The row spanning property then extends this signed equality to the entire columns over F_p. Their supports on ALL rows are consequently identical, since the cast of ±1 into any prime field is nonzero, including characteristic two. Apply the same two-minor argument now on all rows: the original integral columns agree up to a global sign.

Choose w=rank_Q(N) independent actual columns. Their projected nonempty supports must be pairwise distinct. There are at most 2^k-1 such patterns. Therefore

    w <= 2^k-1, for EVERY prime p.

Unlike the predecessor's binary bound, this proof selects a modular spanning row set; it does not require injectivity of signed ternary entries modulo 2 or 3. In fact the argument works over any field under the explicit row-spanning hypothesis. Combine with the earlier third/fourth-minor bounds to obtain k_p(w)=max(ceil(log2(w+1)),min(3,w) for p=3, min(4,w) for p>=5), with just the logarithmic bound for p=2.

## 2. All orders and all defect powers

Keep the predecessor's exact physical transfer N=A[:,U]D[U,:], W=im(N)=L_U intersect L_V, w=rank(W). Use its notation r,s for rank and corank, b,c for intrinsic ranks on U modulo p and V modulo q, d=u-b,e=v-c for defects. A failed cut requires d+e>w, d<=w-k_p(w), e<=w-k_q(w), w<=r,s. The rational side ranks satisfy u,v>=w, so b>=w-d and c>=w-e.

For EVERY integer t with 1<=t<=w, take a nonsingular t-square minor of N. Its modular ranks are at most w-d and w-e, respectively (by the previously established intrinsic-to-displayed rank factorization). Smith normal form makes its nonzero determinant divisible by p^max(0,t-w+d) q^max(0,t-w+e). The unit-pivot Schur complement has signed ternary entries, so Hadamard bounds the square of its absolute determinant by (t-1)^(t-1), with the usual empty determinant convention at t=1. Hence the following inequality is necessary at every t, not just t=w:

    (p^max(0,t-w+d) q^max(0,t-w+e))^2 <= (t-1)^(t-1).

Independently, for EVERY j<=d with j>=1, select b+j rationally independent actual U columns and rows giving a nonsingular physical square of order b+j. Its displayed mod-p rank is at most b, so its determinant is divisible by p^j. If p^j exceeds the earlier ceiling B(n) for every physical minor of order at most n, then b+j>=n+1. This yields b>=n+1-j for each such (j,n), and analogously for c. Here we use only B(10)=4 and B(n)=2^(n-8) for 11<=n<=18, conditional on the earlier all-ground sparse-pivot and census results. The maximum of these bounds and w-d gives lower(p,w,d), likewise lower(q,w,e). No ceiling beyond order 18 is assumed.

Thus any failed cut must have

    r >= max(w, lower(p,w,d)+lower(q,w,e)+1).

The predecessor's intrinsic dual cut on D^t preserves w,d,e, with complementary prime assignment. Its rational ranks also contain the w-dimensional overlap; its physical determinant ceilings are the same after transposition/complementation and row/column signs. The same necessary conditions therefore hold with s in place of r. This is intrinsic duality, not a saturation assumption.

## 3. Exact finite scalar exclusion

The checker loops over ALL nonnegative defects satisfying the cut and logarithmic rank constraints. It computes lower bounds for every admissible power and every t-square bound using BigInt. It keeps the smallest not-excluded rank lower bound; once w exceeds this incumbent, it cannot improve it. Every returned incumbent is <100, so the explicit w<=100 cap loses no potential lower obstruction. Candidates pruned by rank already cannot improve the incumbent; the returned witnesses are scalar profiles, NOT realized matrices or counterexamples.

| distinct primes | prior sufficient rank OR corank | improved sufficient rank OR corank |
|---|---:|---:|
| 2,3 | 19 | 19 |
| 2,5 | 22 | 22 |
| 2,>=7 | 23 | 23 |
| 3,5 | 25 | 26 |
| 3,>=7 | 26 | 27 |
| 5,>=7 | 34 | 39 |
| both >=7 | 61 | 68 |

For larger primes within a class the rank lower bound is unchanged or strengthened, each divisor lower bound increases, and each physical order lower bound is unchanged or strengthened. For two distinct primes >=7, sort the pair and use 7,11 as the least pair. By the same intrinsic matroid-intersection criterion, these thresholds guarantee an actual common basis for the two selected primes. The improved table is conditional on the prior physical incidence, exact transfer and determinant ceilings. It does not assert that the first scalar profiles occur, nor that common bases for varying prime pairs give a unit-index basis.

## 4. Evidence

The new Lean candidates include signed support agreement, ternary-cast zero reflection, projection through a common row-span witness over an arbitrary field, and the finite pattern injection cardinality bound for actual columns. The row-span witness and non-parallelism are explicit hypotheses; extraction of a modular row basis, independent physical columns, Smith normal form, Hadamard, physical transfer and matroid intersection are not kernel-verified here. The strict pinned native verifier and direct axiom audit are required before crediting the candidates as checked. No Lean executable was installed in the local container.

Standalone Node v22.16.0 ran check.js and returned exit 0. Source SHA256 11ff403f63fa03593f0b117b24ab089b341d4e205946ae8e0823fb5ca5f6ca27; stdout SHA256 f516020cf908ece31b9fd14c39711a40f35238e80cb5d67a84cae6d3e25fad57. This is a scalar checker, not a physical census or the unrestricted original.
