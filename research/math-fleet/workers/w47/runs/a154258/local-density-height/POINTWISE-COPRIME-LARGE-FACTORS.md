# Large pairwise coprime factors in every original prime-square input

For every sufficiently large prime m and every eligible original offset u = F_i + F_j² ≤ 2m, put n = m²+u. Write X = log m and L = log X. There are X^(2/3−o(1)) distinct positive odd residuals r ≠ m² of eligible original Fibonacci rows satisfying

    n − exp(X^(1/3)/L) ≤ r < n,
    r = G_r C_r,     1 ≤ G_r ≤ exp(O(X/L³)),

such that the C_r are pairwise coprime. All r are simultaneously free of prime divisors up to z = floor(L/(log L)²). One can replace z by the larger cutoff L sqrt(log L) using the independently proved common-period estimate at 90dc573789b6d57ab7bd21e4b636d9dbb1fbb566. The constants and the size of the menu are uniform in the given i,j and u.

For any fixed ε>0, on all but o(1) of this menu (a relative proportion), C_r has no prime divisor up to X^(2/3−ε). Consequently the *entire* X^(2/3−ε)-smooth part of r, including arbitrary prime powers, is at most exp(O(X/L³)). All but |P| of these coprime factors avoid any adversarially prescribed set P of primes, irrespective of the sizes of its elements. This gives substantial rough parts close to n for every input; it leaves open whether a whole residual is prime.

## Construction of the original rows

Let V=X^(1/3)/L and H=exp(V). For each prime p≤z the invertible Fibonacci-pair recursion permutes pairs over F_p. Its orbit through (0,1) has a period ≤p². The product T of these periods satisfies log T≤2z log z=o(L), so T=X^o(1), and it is a period modulo every p≤z. For s and t take

    0.30 V ≤ s log φ ≤ 0.40 V,
    0.40 V ≤ t log φ ≤ 0.45 V,
    s ≡ i (mod T),    t ≡ j (mod T).

Each interval provides ≫V/T admissible indices. The shifts h=F_s+F_t² lie in (0,H). For successive allowed t the gap between squares is at least the gap between successive Fibonacci squares there, ≫ exp(0.80 V), whereas all ordinary F_s are O(exp(0.40 V)). Thus all h are distinct. Periodicity preserves the parity of each original Fibonacci value and gives r=n−h≡m² (mod p) for every p≤z. In particular r is odd, and the original row remains eligible. Remove the one possible equality r=m². The resulting number K of rows lies between c(V/T)² and C V². Hence K=X^(2/3−o(1)) and K log H ≪ X/L³. Each row gives the exact original equation r+F_s+F_t²=n and r≥3.

## The factor assigned to each row

For chosen residuals r_1,…,r_K define

    G_i = gcd(r_i, ∏_{j≠i} r_j),       C_i = r_i/G_i.

Reducing the product modulo r_i gives the exact identity G_i=gcd(r_i, ∏_{j≠i}(r_j−r_i)). Every difference is nonzero with absolute value bounded by H, hence G_i≤H^(K−1). For every prime p, divisibility p|C_i implies v_p(r_i)>Σ_{j≠i}v_p(r_j); this can occur for at most one i. In particular the C_i are pairwise coprime and are all at least exp(2X−O(X/L³)). A set of h primes can meet at most h of the C_i. Take it to be all primes ≤X^(2/3−ε). Its cardinality is o(K), even by the trivial bound on the number of integers below the cutoff. On every other row, all prime powers in r_i supported on that set divide G_i, proving the full smooth-part bound.

The same separation of large factors holds for every sufficiently large n without a supplied prime-square witness if the small-prime presieve is omitted. To force odd r and admissibility, choose the two index residue classes modulo 3 so that the Fibonacci values have opposite parity when n is even and are both odd when n is odd. Use X=(log n)/2. The product argument is unchanged.

## Explicit hard inputs

The companion exact checker uses each of the four certified Proth roots in proth-simultaneous.json. It enumerates every eligible h with |h−u|≤B and r=m²+u−h odd and different from m²; each such r has a proper factor witnessed by gcd(r,Q). It independently computes G_i both from the product of all other r_j and from the signed differences. The private parts are tested for pairwise coprimality. For radii 16, 32, 64, 128 the numbers of input/residual occurrences are 68, 183, 388, 742 respectively. Across all 92 original inputs, the smallest private factors at the respective roots have 78, 145, 284, 591 decimal digits. Here the residuals really are composite. Dividing out their overlap still leaves nearly their whole size in pairwise coprime factors within each input.
