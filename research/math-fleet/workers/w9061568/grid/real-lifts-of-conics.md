# Integer lifts of the two finite-field parabolas

For an odd prime p let Sₚ contain the points (x,y) in the integer square [0,p−1]² satisfying y ≡ x² or x²+1 modulo p. Regard these 2p points as a real planar set. There are at most four on any line, and

    t₄(Sₚ) ≤ p^(4/3+o(1)).

An elementary argument without the divisor estimate below gives the weaker bound O(p^(3/2)). These statements address this specific choice of representatives. Over the field itself the same residue pairs give p(p−4−χ(−1))/4 four-point lines.

## From a real line to modular differences

A real line through two points has a primitive integer direction (a,b), with maximum coordinate size less than p. Its reduction is a genuine modular line and the points reduce injectively. Since each modular line meets the two conics in at most four points, the real set is five-free. Vertical lines meet it in two points.

For a real four-point line, choose its direction with a>0 and write q=b/a in Fₚ. Its modular line has two lower and two upper roots. Let x be the abscissa of one lower point and u,v those of the upper pair. With a fixed ordering for the choices, let x−u=ak and x−v=aℓ, where k and ℓ are signed integers. Indeed any integral displacement on a line of primitive direction is an integral multiple of that direction. The modular upper roots have sum q, and subtracting the two quadratic equations gives (x−u)(x−v) ≡ 1. In particular k and ℓ are nonzero modulo p and

    a²kℓ ≡ 1,        2x ≡ q+(k+ℓ)a       modulo p.

The four integers a,b,k,ℓ determine at most one real four-line. They first determine x modulo p by the second identity; its unique lower point gives the modular intercept. This modular line has only four points of the finite set. A real four-line reducing to it must contain the four prescribed integral representatives and is unique if it exists.

## Count primitive directions and differences

Partition directions into dyadic bins D ≤ max(|a|,|b|) < 2D. Set L=⌊(p−1)/D⌋. The square bounds give |k|,|ℓ|≤L by using the larger component of the direction, including the second coordinate if necessary.

- There are O(D²) direction choices. For each direction and k, the first congruence gives exactly one residue class of ℓ. With |ℓ|≤L<p there are at most two lifts. This yields O(D²L)=O(pD) possibilities.
- For each of O(L²) pairs k,ℓ, the quadratic congruence has at most two possible residues for a; choosing 1≤a<p gives at most two integers. There are O(D) choices for b. This yields O(DL²)=O(p²/D) possibilities.

Summing the smaller of these two bounds over dyadic bins up to and past √p gives O(p^(3/2)) because each side is a geometric sum.

For the stated exponent, once a direction has been fixed, the signed product kℓ is fixed modulo p. The interval [−L²,L²] contains O(1+L²/p) possible integer products. Each is nonzero and has p^o(1) signed ordered factorizations, uniformly for 1≤|kℓ|≤p². Here the standard divisor estimate τ(n)≪_ε n^ε suffices. It follows directly by splitting primes q into the finite set q<2^(1/ε) and its complement; for large primes (v+1)≤2^v≤q^(εv), while each small prime contributes at most sup_v (v+1)/q^(εv)<∞ to the implied constant.

A bin therefore contributes O((D²+p)p^o(1)). For D≤p^(2/3) this is at most p^(4/3+o(1)). For D>p^(2/3) the second elementary count is at most O(p^(4/3)). Summing O(log p) bins proves the bound. As no five-point line is present, these arguments bound the exact four-point-line count.
