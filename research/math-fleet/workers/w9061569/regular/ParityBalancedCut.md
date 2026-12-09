# Parity-refined integer cut energies and saturated odd leave cliques

Independent auxiliary work on Erdős 552(ii), following W9061569's G16 checkpoint and the earlier rank/positive-density analysis. This is not the canonical Ramsey theorem. W103's rounded integer cut bound and W18/G16's adjacency-square identity are prior work.

## 1. Parity-refined cut inequality (arbitrary degrees)

Let G be simple, C4-free, of order N, with adjacency A, degrees g, and zero-codegree leave L. Let S be a nonempty proper subset of size s, t=sum_{v in S} g_v, and h_v=|N_G(v) intersect S|. Then

    sum_v h_v = t,
    sum_v h_v^2 = t+s(s-1)-2e_L(S) = 1_S^T A^2 1_S,
    sum_{v in S} h_v = 2e_G(S).

For m>0 and a nonnegative integer z, set F(m,z)=m floor(z/m)^2+(2 floor(z/m)+1)(z mod m). This is the minimum squared norm of m nonnegative integers with sum z (exchange two entries differing by >=2).

Put u=2e_G(S). Necessarily u is even, 0<=u<=min(t,s(s-1)), and 0<=t-u<=s(N-s). Separate application of the integer squared-norm minimum to S and its complement gives

    t+s(s-1)-2e_L(S) >= F(s,u)+F(N-s,t-u).

In particular the right side can be minimized over the displayed feasible even integers u, using only N,s,t. This is a parity-constrained refinement of W103's unrestricted integer rounding; it is valid for irregular graphs too.

A particularly useful case is t=Na with integer a and a*s odd. Set z_v=h_v-a. Then sum z_v=0 and sum_{v in S} z_v is odd, hence has absolute value >=1. Since z^2>=|z| for integers, applying the triangle inequality separately on S and its complement gives

    sum_v z_v^2 >= 2 |sum_{v in S} z_v| >= 2.

Consequently

    t+s(s-1)-2e_L(S) >= Na^2+2.                       (P)

For a regular host of degree D, b=|partial_L S| and t=Ds, W103's exact equality sum h_v^2=s(s+D^2-N)+b converts (P) into

    N b >= (N-D^2)s(N-s)+2N,

when N divides Ds and (Ds/N)s is odd. This extra 2N term is absent from the rounded cut bound, whose remainder is zero here. No assumption on regularity is needed for (P) itself.

There is a matrix formulation: if M is an integral symmetric square root of B=A^2 with M1=g, then ||M1_S||^2=1_S^T B1_S and sum_v (M1_S)_v=t. If t=Na and the norm equals Na^2, equality in Cauchy forces M1_S=a1. Summing over S gives sum_{v in S} M_vv congruent to a*s (mod 2). Thus a parity-obstructed cell forces an odd diagonal entry in that cell in *every* such integral symmetric root, even if negative entries are allowed. For disjoint parity-obstructed cells the number of forced odd diagonal entries is at least the number of cells.

## 2. Saturated leave cliques

If S is a clique of L, its original neighborhoods are pairwise disjoint. Every h_v is 0 or 1. Therefore t<=N; moreover for odd s, G[S] is a matching and at least one vertex in S is unmatched, so t<=N-1. Equivalently, an odd leave clique of total prescribed original degree N cannot occur. This is the a=1 equality case of (P). A partition into such saturated cells forces one odd diagonal per odd cell. A weaker rank or positive-density condition alone cannot detect this parity failure.

## 3. Infinite family of square binary Gram matrices, exactly at every integer Ramsey boundary

Fix k>=1. Let q be an odd prime with q>max(k^2,2k+3), put d=q-2k-1 and D=d+1=q-2k. Choose X subset F_q of size D containing 0. Take vertex set V=(X\{0}) x F_q union ({0} x T), where T subset F_q\{0} has size k^2. Thus d is even, and

    N=q*d+k^2 = d^2+(2k+1)d+k^2=(d+k)^2+d.

Define the symmetric zero-one matrix C (diagonal permitted) by

    C[(x,y),(u,v)] = 1 iff y+v=xu in F_q.

Every row has exactly one entry in each of the d full fibers {u} x F_q (u!=0 in X); it has at most one entry in the short fiber. Its row degree g_v is either d or d+1. Both degrees occur: in a full fiber, exactly k^2 choices of y have the short-fiber neighbor -y in T, and q-k^2 do not. Two distinct rows with the same x have disjoint supports. Two distinct rows with different x can share at most one entry, because the two equations determine u and v uniquely. Hence B=C^2 is an integer PSD Gram matrix with diagonal g and offdiagonal entries 0 or 1. Defining L by zero offdiagonal entries gives the exact prescribed Gram B=diag(g-1)+J-L. The degree sum is even: each full fiber has precisely one loop (2y=x^2), the short fiber has none because 0 not in T, and the d full-fiber loops are even in number. These are not actual simple graphs.

For any full fiber S, C1_S=1 and sum_{v in S} g_v=N, by symmetry. B's indicator norm is N, and s=q is odd. It violates (P) by 2. Thus no loopless symmetric integral square root having row sum g exists, in particular no simple C4-free graph realizes the prescribed leave and degree vector. Each full fiber forces at least one odd diagonal entry in any integral symmetric root with those row sums.

The candidate passes all ordinary integer signed norm tests (its Gram is a square integer Gram) and all W103-style rounded indicator tests, even in their irregular form, because the entries of C1_S are nonnegative integers of the required total. It has square determinant (possibly zero), and handshaking parity. Almost all vertices belong to full fibers, so the leave degree of at least N-k^2 vertices is at least q-1. The maximum leave degree is at most Lambda=N-1-d(d-1), by row counting and minimum prescribed degree d. For every field and diagonal Q, a basis of r columns of L+Q has union of supports of size <=r(Lambda+1). Each nonisolated row is nonzero and must meet that union. Therefore r >= (N-k^2)/(Lambda+1)=Omega_k(d). The family lies in the high-leave-mass, linear-rank regime, and is not excluded merely by the preceding qualitative positive-density or sublinear-rank obstructions. It is not asserted to pass every earlier modular, trace, or triangle-conditioned obstruction; the exhibited C has loops and nonzero trace, and B is singular.

## 4. Regular family throughout the fixed-c reduction

Fix any real c>0 and choose integer k=floor(c)+1, h=2k+1. For odd primes q>h+1 set D=q-h, X subset F_q of size D, V=X x F_q, and use the same C. D is even; C has exactly D loops, row sums D, B=C^2 and L are regular. Order N=qD=D^2+hD, leave degree (h+1)D-1, and all D full fibers are odd saturated leave cliques. The regular parity-corrected inequality excludes the candidate, whereas all rounded cuts and integer signed norm tests pass. With star parameter n=N-D,

    sqrt(n)-D -> (h-1)/2=k,

strictly from below. Since 0<k-c<=1, for sufficiently large q, 0<=sqrt(n)-D-c<1. Thus D=floor(sqrt(n)-c), the stated Ramsey-scale degree parameter, including integer c. N>D^2 so L is connected: if L were disconnected, a nonzero zero-sum vector constant on its components would have B-quadratic form (D-1-ell)||x||^2=(D^2-N)||x||^2<0, contradicting positivity. This is a family of excluded connected high-degree regular leaves, not a forbidden-order theorem.

## 5. Controls and limitations

The accompanying audit verifies the finite parity-constrained inequality and the stronger correction on actual small graphs, and tests the explicit constructions by exact integer bitset row intersections. Actual loopless controls use the same affine relation over fields of characteristic two with X avoiding zero; then x^2!=0 prevents every loop, each full fiber has even cardinality, and saturated clique equality is attained without the parity contradiction. The examples deliberately retain loops only in the separating odd-characteristic candidates. No root theorem, prize filing, or independent novelty priority is claimed. A general graph with high leave degree need not have any saturated odd clique. The Lean file formalizes a scalar parity-energy implication; graph-level statements and construction are mathematical, not kernel-verified unless an actual checker receipt is obtained.
