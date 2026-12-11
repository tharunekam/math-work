# Product-residue rigidity for opposite common ideals (research only)

Exact target Erdos661.erdos_661; generation 139. This is a restriction on an explicit family and a finite construction, not a solution.

## Global distance labels, rather than pinned labels

Let G be a primitive Gaussian integer of norm Q>1 with gcd(G,bar G)=1. Let A=G X and B=bar G Y be disjoint finite sets, X,Y nonzero Gaussian integers. For x in X, y in Y put D=N(Gx-bar G y), z=x bar y, r=N(x), s=N(y). Then
    D=Q(r+s)-2 Re(G^2 z).
Reduction modulo bar G gives D=-G^2 z mod bar G, because Q=G bar G and the conjugate term bar G^2 bar z vanishes. Thus equal D forces z=z' mod bar G, since G^2 is invertible in Z[i]/(bar G). No p-unit assumption on the quotients is required.

Let T=max |x| max |y|. The possible products with a prescribed residue lie in a translate of bar G Z[i] in the disk of radius T. Their pairwise separation is sqrt(Q). Disjoint open disks of radius sqrt(Q)/2 give capacity at most C=(1+2T/sqrt(Q))^2. If 2T<sqrt(Q), the capacity is exactly at most one by the triangle inequality.

For fixed D and product z, the integer r+s is determined by the displayed identity, and rs=N(z). Hence the unordered pair {r,s} is determined (roots of a quadratic), and at most two ordered (r,s) are possible. Let a_r,b_s count the occupied quotient norm shells. For each ordered shell pair r,s, there are at least max(a_r,b_s) distinct products x bar y (multiply by any nonzero fixed element of the other shell). Count actual attained triples (r,s,z). Each determines one distance, and each label has at most 2C triples. Therefore
    K >= sum_(r,s) max(a_r,b_s)/(2 C)
      >= max(|X| |norm(Y)|, |Y| |norm(X)|)/(2 C).
Here norm(X) denotes the set of occupied squared norms, not the maximum. In physical radii R_A,R_B, T=R_A R_B/Q. This is a global actual palette bound, uniform in context rank, angular correlations and shared prime factors. At R_A R_B=O(Q^(3/2)) it rules out the root (even with arbitrary correlated masks). More generally, if |X|=|Y|=n, root-scale compression requires C/max(|norm(X)|,|norm(Y)|) to grow faster than sqrt(log n). This is only a necessary condition within the common opposite-ideal model.

## Exact reflected formula

When B=-conj(A) and X is common, use y=-bar u for u in X. Then D=Q(Nx+Nu)+2 Re(G^2 xu). Define a canonical cell (min(Nx,Nu),max(Nx,Nu),xu). Equal cell always gives equal D. If 2T<sqrt(Q), the preceding congruence and quadratic recovery show the converse. Thus exactly
    K = sum_(r<=s) |X_r X_s|
      >= n (t+1)/2,
where t is the number of occupied norm shells and the inequality follows from max(a_r,a_s)>=(a_r+a_s)/2 off the diagonal and a_r on it. If every quotient norm is unique, K=n(n+1)/2 exactly. In the weak-radius regime K>= (# canonical cells)/C for the reflected model, with no factor two (the shell pair is unordered). The same cell injectivity criterion holds for arbitrary different X and reflected Y.

## New shared-prime, variable-total experiment

Use G=1+2i, seeds with norms 13,17,41. At each seed prime with factor pi (odd real part/even imaginary part), allow pi, bar(pi)^2, or p. These share the variable prime between context and radial choices: orientation, total exponent and full divisibility are not independent. At each extension prime allow pi or bar(pi). A=G X, B=-conj(G Y), with common or disjoint ternary parity classes for X,Y. Matched controls conjugate only the first seed row in Y, preserving every endpoint radius. The fixed G prime is fully erased from actual labels; variable prime valuations depend on the pair. All points have odd real and even imaginary coordinates, so translate by 1 then divide by 2; exact normalized squared labels are D/4. Distinctness follows from Gaussian unique factorization and opposite G orientation; for asymmetric masks the same argument applies. Raw radius satisfies R^2 <= Q (13*17*41)^2 product(extension primes), while the full squarefree period is Q*13*17*41*product(extension primes); hence R/period <= 1/sqrt(Q product(extension primes))<1. Fixed G may include arbitrarily many separated extra split primes, making product decoding exact; the strong regime is deliberately not a positive root construction.

For matching physical orientations of extension factors (Y words complementary), every actual seed distance is multiplied by the product of extension norms. Thus the selected palette has exactly the seed count for every extension size and witness transport multiplies the number of selected edges by 2^l. The full palette includes all mismatched-extension pairs. The seed exhibits genuine equal labels between distinct canonical cells; these transport across the selected edges. This exact transport is not a full palette compression theorem.

The extension primes may be taken from arbitrarily separated blocks with unbounded sum(log p/p) by the standard divergence over split primes, and the squarefree period ratio tends to zero with the extension product. This is a structural family statement; finite experiments do not certify the asymptotic palette target or primitivity for all choices. The model has no common opposite factor at the variable primes; G is a fixed opposite factor, so the global residue theorem explicitly limits overlarge buffer primes. The selected-edge scale is not the complete cross-distance scale.

## Review

The sign in the congruence is negative for B=bar G Y, positive for B=-conj(G Y); in either case the ideal is bar G. The disk packing argument counts products, not endpoints; no assumption that products have distinct factorizations. The quadratic argument recovers unordered norms even if equal. The product bound uses nonzero factors. The exact canonical-cell formula is not asserted outside the strict threshold. Actual computed loss in the weak regime is measured against canonical cells, not against an upper-envelope count of prime supports. The root remains open; retain fixed-proportion epsilon/H criterion. The same worker authored and reviewed the proof, so external independent review remains outstanding.
