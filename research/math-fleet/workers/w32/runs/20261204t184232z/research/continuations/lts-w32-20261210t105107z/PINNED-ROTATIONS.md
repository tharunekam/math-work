# Pinned rotations in fully erased signed blocks: a new necessary budget and an exact construction

Research only; not a root solution.

## Rotation budget

Let Q be a squarefree product of split primes partitioned into blocks, and choose one Gaussian prime above each p. Each point has one omitted chosen prime in each block, and at p its chosen/opposite residues are respectively (-2,1) for the omitted slot and (0,-1) otherwise. A fixed common Gaussian multiplier which is a unit at all target primes is allowed, as is a buffer shift zero in both fields. Work with the antipodal cross vectors z=a+b, z'=a+c; suppose b != c, |z|²=|z'|²=L>0. Write z=g u, z'=g v in Z[i], with gcd(u,v)=1 and D=N(u)=N(v)>0. Let E be the product of target primes at which the omission indicators of b,c differ, C=Q/E, and C0 the product of primes in C at which a,b do not both omit the slot (equivalently a,c do not both omit it).

At a changed slot the pin cannot omit that slot: otherwise one label is nonzero mod p (both endpoint indicators 1) and the other is zero mod p. Thus the two vectors have opposite single-prime divisibility patterns at each p|E. It follows that p|D, so E|D.

At every p|C the vectors have identical residues in both fields and at least one residue is nonzero. If both residues are nonzero, g,u,v are units in both fields. If exactly one is nonzero, equality of norm valuations and absence of the opposite prime factor imply that the valuation at the vanishing prime is identical for z,z'; it is entirely in g. Again u,v are units in both fields. In either case g is a unit in at least one field, and z=z' in that field implies u=v there. Equality of norms says u_plus*u_minus=v_plus*v_minus mod p; since both are units, equality in one field gives equality in the other. Thus the rational integer p divides v-u in Z[i]. Multiplying distinct p gives C|v-u. For p|C0 exactly one chosen/opposite residue vanishes, so p|N(g). Therefore C0|N(g).

Since z != z', v-u != 0, hence C² <= N(v-u) <= 4D. Combining these independent constraints yields
    E | D, C0*D | L, C² <= 4D,
    L >= C0*max(E,C²/4).
If endpoints have physical radius at most R, L<=4R², hence 16R² >= C0*C² and 4R² >= C0*E. These are necessary, not sufficient, bounds. For points of the same omission type with extra quotas, E=1 and C=Q, so even a single pinned collision requires 16R² >= C0 Q². For a type family of width four, each changed block changes exactly two slots, so C contains at least half its target primes, including all primes of unchanged blocks. The budget applies to actual pinned norm coincidences, not just vector equalities, and does not assume clean labels or full Cartesian masks. If R is bounded below this threshold for all compatible pairs, the pin is injective. A large active buffer can evade the radius obstruction.

## Explicit shared-pin construction

For any finite collection of width-four target blocks, use all words t in {0,1,2,3}^b. Reserve a pair of extra split primes r,s. Put M=Qr. Initially choose normalized Gaussian points w_t by scalar CRT in both coordinates, with the prescribed target residues and w_t=0 mod r. Partition words into groups of four either by the first coordinate (local mode), or by simultaneous cyclic shifts in all coordinates (diagonal mode). For each group select a,b,c with first slots 0,1,2. The pin differs from both of the other words at all changed slots.

Construct T by CRT modulo M: at unchanged target primes and r, T=0; at changed p take T=+/-1/iota_p such that u=1+iT vanishes in the field where z=a+b should vanish; v=conj(u) vanishes in the other field. Choose T even, so u,v are coprime in Z[i]: a common divisor divides their sum 2, but u has odd norm. Construct g by CRT in both fields. Wherever u is nonzero choose its residue to give the required z residue; wherever u vanishes, v is nonzero and the required z' residue specifies g. At unchanged primes u=v=1 and z,z' have identical prescribed residues. At r prescribe g=2Q. If the current pin is w_a, replace the other two coordinates with
    w_b = gu - w_a - 2Q,
    w_c = gv - w_a - 2Q.
These retain all target residues and w_b,w_c=0 mod r. All groups are disjoint. The fourth point remains unchanged.

Choose delta a Gaussian prime of norm s, pi_r of norm r. Lift every word to two points
    a_(t,0)=delta*(w_t+Q),
    a_(t,1)=delta*w_t+Q*r*pi_r.
Take A to be all lifted points and B=-A. Distinctness follows from the target omission word and the buffer chosen-prime pattern: bit 0 omits r and bit 1 omits s. Negation does not change divisibility; each type has one nonzero point, so A and B are disjoint. At target p all offsets vanish and delta is a unit, so the exact chosen-side and opposite-side patterns are preserved. In particular all differing omitted slots are erased from the actual norm, and there is no common opposite target factor. All mixed pairs have the pair-dependent chosen-side divisor given by their unselected slots. For every reserved triple, the bit-0 pin has cross vectors delta*g*u and delta*g*v and hence a genuine repeated distance. There are 4^(b-1)=n/8 distinct such pins in EACH color, where n=2*4^b. This is only multiplicity two, not a growing average fiber. The radius satisfies
    R/q <= (max_t |w_t|+Q)/(Qr sqrt(s)) + sqrt(r)/s,
where q=Qrs. The normalized points and r are fixed before choosing s, so arbitrarily small R/q is possible via arbitrarily large split primes, with s actually used as a buffer omission type. The existing split-prime tail-mass result allows unbounded weighted mass across separated macroblocks of these width-four blocks; no strong separation of every mini-block is asserted. No asymptotic primitivity or favorable palette bound is asserted.

## Exact experiments and independent replay

pinned-rotations.js generates six cases (local and diagonal for b=1,2,3; the b=1 modes coincide). Every buffer s has a Proth primality certificate and a checked Gaussian representation. The complete antipodal cross palettes, including mixed buffer types and all nonwitness pairs, were counted. Results (n, control K, constructed K, pin deficit): 8,27,29,1 for both modes; 32,326,395,4 local and 32,326,391,4 diagonal; 128,3522,5630,16 local and 128,3522,5710,16 diagonal. All constructed spectra have gcd 1 and max pinned fiber exactly 2. Controls use the same prime set within each case but smaller radius; b=1 controls have gcd 4. No same-radius improvement is claimed. The six constructions worsen the complete palette relative to their controls despite actual pin collisions. The controls use scalar CRT representatives, not the earlier exact Cartesian reflection family.

replay.js reads the saved coordinates and independently recomputes norm sums using expanded dot products, point residue patterns, complete target erasure for every edge, prime certificates, disjointness, gcd, radius and each actual witness/budget. It replayed 69,888 mixed pairs, 820,224 prime-edge checks, 7,296 point checks, 42 shared-pin witnesses, six certificates, including repeated b=1 controls. This is a separate implementation by the same worker, not an external review. The pinned-rotation budget is a general ordinary mathematical argument; the Lean interfaces only cover the elementary algebra, not the Gaussian gcd/CRT proof. Root remains open. 
