# Radial-norm gcd suppression (research only)

Let q,T,S,Z_a,M_a be as in generation 77's SHARED-FULL-ENERGY.md. Write U_b=N(b)/q, Z_b=gcd(q,Re b,Im b), V_b=U_b/Z_b (positive integer). No assigned orientation is needed. Suppose V_b<=R for all opposing points. The following counts actual ordered distinct equal-distance pairs at a pin, not potential modular edges.

**Radial gcd transfer.** For any b,c, gcd(U_b,U_c) divides gcd(Z_b,Z_c)*V_b*V_c. Proof prime by prime: min(z_b+v_b,z_c+v_c)<=min(z_b,z_c)+v_b+v_c. Thus if gcd(U_b,U_c)>=L then gcd(Z_b,Z_c)>=L/R^2. Put D=ceil(L/R^2). For D>=2, generation 77 gives
 E_a^{rad}(L) <= M_a/(D-1).
If all points in a subset B' have U_b divisible by L, the same bound holds for its collision energy and |B'|^2<=K(|B'|+M_a/(D-1)). This works for arbitrary integer L, even if L does not divide q.

**Squarefree radial-divisor improvement.** If d|q and d|U_b for all b in B', every collision in B' has gcd(Z_b,Z_c) divisible by d/e for some e|d with e<=R^2: take e=d/gcd(d,Z_b,Z_c), so e divides V_b V_c. Sum the exact shared-full-divisor bound over those e to obtain
 E_a(B') <= M_a/d^2 * sum_{e|d,e<=R^2} e^2 <= M_a * tau(d) R^4/d^2.
For arbitrary integer d one may use gcd(d,q) in the latter estimate, or the first estimate with d itself.

**Consequence in the near-square-root budget.** Assume T=n^(1/2+o(1)) and K=o(n) for balanced masks in S. Generation 76 implies Z_b>=n^(1/2-o(1)) uniformly at every pin of either color, so R=max V_b=n^o(1). M_a<=n^(1+o(1)) uniformly. For each fixed delta>0 only n^(1-delta+o(1))=o(n) actual ordered collisions at any pin can have gcd(U_b,U_c)>=n^delta (if delta>1/2, none eventually). Since Cauchy-Schwarz implies E_a>=n^2/K-n=omega(n), almost all collisions must connect almost-coprime radial norms. In particular same-origin-radius collisions contribute at most n^(1/2+o(1)), uniformly: when U_b=U_c, their gcd is U_b>=Z_b>=n^(1/2-o(1)). This excludes compression based primarily on equal-origin-radius or large-common-radial-divisor collisions even in masks with many different full-slot types. If the set of radial norms is covered by r subsets each consisting of multiples of a common d>=n^delta (the divisor can differ per subset), assigning each point to one such subset yields n<=r K + sqrt(r K * sum_i E_a(B_i)); the uniform bound above gives r>=n/(K+sqrt(K*n^(1-delta+o(1)))) and, if r=n^o(1), the sharper n<=r K+o(n). No claim that a small such cover always exists.

Review: gcd transfer holds for all positive integers, not just squarefree U; d/e used in the second estimate is a rational full divisor of q and hence is eligible for the generation 77 bound. For the cover, sum |B_i|<=K+sqrt(K E_i) and use Cauchy-Schwarz; empty subsets contribute zero. These are conditional model obstructions, not an asymptotic upper bound. Prior energy theorem is ordinary mathematics, not kernel checked.
