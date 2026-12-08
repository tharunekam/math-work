# Simultaneous exclusion on every shallow Fibonacci row and column

The two populations, local congruences, genuine largest prime B+d₀ and disjointness conclusions of one-genuine-prime-in-a-growing-window.md can be strengthened simultaneously. Let H bound a center, let i,j be the ordinary and squared Fibonacci indices of any genuine representation at one of its three original inputs, and put

    a=min(i,j), v=max(i,j), ε=10⁻¹⁶.

For every prime-square center in the new family, every such representation satisfies

    v sqrt(a) log(2a) > ε sqrt(log H).

At the comparison nonsquare centers this holds for every representation except those of the unique prescribed prime B+d₀. The earlier isotropic displacement lower bound U=exp(10⁻¹¹(log H)^(1/3)) holds at the same time. Thus on any fixed ordinary row or fixed squared column k, a square-centered true witness requires the other index to exceed c_k sqrt(log H). Its shift exceeds exp(c′_k sqrt(log H)) for all sufficiently large H. At the nonsquare center the same separation holds for any other prime witness in that row or column. The constants c_k,c′_k are positive and may depend on k. The modulus comparison through 2⌊10⁻²⁹ log H⌋, the exact least factors, the global two-axis exclusion and the counts of true roots and nonsquare centers are preserved.

## A modulus proportional to each individual displacement

Keep all displacements excluded by the previous growing-window theorem. For each integer a≥2 additionally exclude the pairs whose smaller index is a and whose larger index is at most

    L_a = ε sqrt(log H)/(sqrt(a) log(2a)).

For each applicable input h and displacement d=h−F_i−F_j², omit 0,d₀ and any displacement already covered. Choose a fresh split prime for −d. For the modulus in this choice, start with eight times the odd radical of |d| and successively double until it exceeds max(2|d−d₀|+100,(1+log H)²). Call the result K_d. One has log K_d≤2v+O(1+log log H), since F_i+F_j²≤2^(2v+1). Theorem 3.2 of Maynard gives ≫K_d^(13/2) primes q≤K_d⁸ in the class 1 mod K_d. Every such q exceeds (1+log H)² and |d−d₀|, and −d is a nonzero square modulo q by quadratic reciprocity. There are sufficiently many to avoid all previous choices: the inherited modulus has only O(log H) distinct prime factors, even with all the preceding balanced-window assignments. Set the square-root class and free center in the common square −d at q, preserving the positive class for d₀.

The term v in this modulus bound is important. Bounding every modulus by the size of the longest row would charge that longest row for each much smaller displacement. Each fixed a yields at most six choices at any v, including both orientations and all three original inputs. Thus the sum of the v terms is at most

    6 Σ_{a:L_a≥a} L_a² ≤ 12 ε² log H.

Indeed Σ_{a≥2}1/[a log²(2a)] ≤ ∫₁^∞ dx/[x log²(2x)] = 1/log 2 < 2. Also L_a≥a implies a≤(ε² log H)^(1/3) for a≥2. The total number of extra pairs is O((log H)^(2/3)), by summing L_a and bounding Σ_{a≤A}a^(−1/2)≤2sqrt(A). All O(log log H) charges in log q therefore contribute o(log H). As log q≤8 log K_d, the total extra log modulus is at most

    (192 ε²+o(1)) log H.

Together with the earlier balanced window and the least-factor classes, the total loss in the final Maynard counts is at most

    555/A + 24·10⁻²⁹ + 810·10⁻³³ + 288·10⁻³² + o(1) < 4·10⁻²⁷,

where A=151245012679864332769292878125. Every extra divisor is H^o(1), since v≤ε sqrt(log H)/(sqrt(2) log 4). It is consequently a proper divisor at all kept positive residuals. This proves the new exclusion without changing the lower exponents of either family.

Finally F_v≥2^((v−2)/2) for v≥2, and F_i+F_j²≥F_v whichever coordinate equals v. This gives the asserted exponential separation on each fixed coordinate. The conclusion is conditional on a representation only for the square-centered prime, where individual existence is still open. On the free-center side the designated prime is guaranteed to exist.
