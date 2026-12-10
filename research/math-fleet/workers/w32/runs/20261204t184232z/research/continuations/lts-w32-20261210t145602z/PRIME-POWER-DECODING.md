# Prime-power decoding: a uniform obstruction to coupled chord products
Research-only. Strengthens the generic pinned obstruction in COUPLED-CHORDS.md to an exact result for EVERY representative satisfying explicit second-order congruences, without a genericity hypothesis. This is not an obstruction to arbitrary special rotations.

For each bit j choose one (or more) split primes p>2^b distinct from other bits, and a p-adic square root iota of -1, defining the component embedding i -> iota. Set
    1+iota*T_j = p^2 mod p^3,
    T_l = p*2^l mod p^2  (l != j, indices l=0,...,b-1).
All scalar constraints and even parity coexist by CRT, and reduce to the same split-axis conditions mod p. Additional primes with identical prescriptions can be appended for arbitrarily large weighted mass. Put r_l=(1-i T_l)/(1+i T_l). At this component write v=v_p normalized by v(p)=1. Then v(r_j)=-2, p^2*r_j=2 mod p. For l!=j, r_l=1-2*iota*p*2^l mod p^2. Thus for any nonempty word k omitting j,
    r^k-1 = -2*iota*p*sum_{l!=j}2^l*k_l mod p^2,
with valuation exactly 1 because 0<sum<2^b<p.

## Distinctness and disjointness without generic choices
Normalize each point by M_0=H_0^2. Pins are r^h, targets r^h(r^k-1), k nonzero. At the bit-j prime the target valuation is
    (h_j,k_j) = (0,0): 1; (1,0): -1; (0,1): -2; (1,1): -4.
All four values differ, hence the entire ordered (h,k) is determined by the valuations. They also prove targets nonzero. Pins have valuation -2h_j and are distinguished by their words. A target with some zero bit in k has valuation 1 or -1 there, different from any pin. If k is all ones and h is nonzero, a valuation -4 differs from every pin. The sole remaining target is r^all-1, whose valuation vector matches pin r^all; they are not equal and cannot be negatives (2*r^all=1 contradicts |r^all|=1). Negating does not change valuations, so the same analysis proves no antipodal equality between distinct points. Nonzero points cannot be their own negatives. Hence A and -A are disjoint and each has exactly t^2 points for every strengthened CRT representative.

## Exact pinned decoding
For the squared label at P_0 and target h,k, divide by L=N(M_0). The rational real number S is
    3 + r^(h+k)+r^(-h-k) - r^h-r^-h-r^k-r^-k.
If h=0 this is 1. If both h,k nonzero, put lambda=r_j and A=r^(h with j removed), B=r^(k with j removed), which are units congruent 1 mod p.
- Both bits one: unique leading term lambda^2 A B gives v(S)=-4.
- Both bits zero: v(S)>=0.
- Exactly one bit one: without loss h_j=1,k_j=0, so k is nonempty and omits j. S=3+lambda*A*(B-1)+lambda^-1*A^-1*(B^-1-1)-B-B^-1. The unique lowest-valuation term has valuation -1. Furthermore S/(p*lambda) mod p equals -2*iota*sum 2^l*k_l, since A=1 mod p and all remaining terms have valuation >=0 before division.
Thus the valuation vector identifies the coordinatewise sum h+k. If no singleton bit exists then h=k. If there is a singleton bit, the normalized residue just given identifies the entire word lacking that bit (binary encoding strictly below p); the other is recovered by subtracting from h+k. This identifies the unordered pair {h,k}, regardless of all CRT choices. Conversely exchange symmetry guarantees equality for swapped pairs.

At P_0 and another pin h the normalized label is 2+r^h+r^-h, with valuation -2 exactly at its nonzero bits and 0 otherwise (at zero bits all ratios are 1 mod p and the label is 4 mod p). Such labels are distinct and do not equal any of the nonzero h,k target labels, whose valuations are -4,-1,or >=0 and at least one is negative. The h=0 pin has label 4 and all common targets h=0 label 1. Therefore the exact actual P_0 palette has t+1+t(t-1)/2 labels for EVERY representative; total K>=n/2. The previous primitive-spectrum argument and exact t+2 unit-edge count remain valid, since mod p constraints are unchanged. The prior buffer lift applies using the full prime-power CRT period prod p^3 if desired; translation by this period preserves the strengthened congruences. Bit0 preserves the obstruction. This rules out this particular strengthened coding route, not arbitrary first-order choices.

## Replay
coded-chords.js chooses two distinct split primes per bit in separated blocks, uses modular square-root lifting to p^6 and CRT modulo p^3, and checks each actual point valuation, each actual pin label valuation, all decoded singleton-bit residues and reconstructed unordered pairs, every mixed squared distance and all actual edge divisibilities. b=1,2,3 (t=2,4,8) give n=4,16,64 and K=7,58,662; exact pin counts 4,11,37. All complete spectra primitive. Raw radii large; no subperiod finite claim for these stronger examples. The complete arithmetic checks reproduce the ordinary proof, not external independent review. No Lean declaration about this p-adic theorem has yet been checked. The four algebraic interfaces in the previous checker candidate remain separate.
