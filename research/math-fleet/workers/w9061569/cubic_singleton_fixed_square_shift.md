# Cubic-plus-singleton obstruction at every fixed square shift (G26)

## Statements and scope

Let G be an actual simple C4-free graph with minimum degree d, adjacency A, and order N=d²+floor(d/2)+eta, eta in {0,1}. Suppose its nonprincipal eigenvalues, counted with multiplicity, consist of the three roots of a monic irreducible integral cubic (common multiplicity M), one distinct integral root e (multiplicity K), and r=o(sqrt(d)) exceptions. The following statements hold for any hypothetical sequence d→infinity:

1. Both M and K are macroscopic. The cubic must have mixed signs; M/N,K/N→1/4. Every subsequential triangle-edge fraction limit lies in {0,1/2,1}.
2. If dist(sqrt(d),Z)≤1/32, the triangle-edge fraction has liminf at least 1/2. This uses the actual signed-distance fifth-moment cap of the preceding G26 checkpoint, not a prescribed leave.
3. For every fixed integer ell, put d=h²+ell, h a positive integer tending to infinity. Then the entire assumed cubic-plus-singleton sector is impossible along odd h, even with r=o(sqrt(d)).
4. For every such fixed ell, it is also impossible along even h if the principal irreducible factor is quadratic and r=1, consisting of its other conjugate. In particular, at both nearest Ramsey bands, irregular six-distinct-eigenvalue graphs with quadratic principal factor and an irreducible cubic plus singleton nonprincipal factor are excluded for all sufficiently large d in every fixed square-shift progression.

The proof is asymptotic at fixed ell (no explicit threshold). It neither excludes arbitrary d in the last family, nor other spectral families, nor proves the full Ramsey root. It continues the signed fifth cap milestone 8aee4e7e14c71b809feec830bbe1722f85c328c3 and does not replay G16 private-pair/isolate results or W103 rounded cuts.

## 1. Actual graph input

For large d, every vertex degree g_v=d+u_v lies in {d,d+1}, because g_v(d-1)<=N-1 by disjoint length-two paths. The graph is connected since every component contains at least 1+d(d-1) vertices. Put alpha=mean(u_v). The principal eigenvalue lambda is simple, d<=lambda<=d+1, and all other roots are O(sqrt(d)), by A²=J+diag(g-1)-L and the O(d) row bound on the zero-common-neighbor leave L. The precise principal expansion (as in submacro_quadratic_pairs.md) is
 lambda=d+alpha+alpha(1-alpha)/d+O(d^(-3/2)).
Indeed in the decomposition along the normalized all-ones vector the off-diagonal block has squared norm alpha(1-alpha) and the compression has norm O(sqrt(d)), so Schur elimination gives the expansion. The high-neighbor capacity bound there gives limsup alpha<=1/2: a high vertex has at most N-d² high neighbors, while u^T A u=Nd alpha²+O(N sqrt(d)) by the centered spectral bound. We use 0<=alpha<=1/2 in limits only.

The exact trace identities tr A=0, tr A²=N(d+alpha), tr A⁴=N(2d²-d+(4d+1)alpha) follow from counting closed walks; the neighborhood of each vertex is a matching, so 0<=tr A³<=N(d+alpha). For x=N-d²-d/2 bounded, define
 E=sum_{z != lambda}(z²-d)².
The precise expansions, uniform in alpha and bounded x, are
 E=(3/2-2alpha)d³+O(d²),                                     (1)
 E=(3/2-2alpha)d³+(x+2alpha-3/2-2alpha²)d²+O(d^(3/2)).       (2)
For (2), tr(A²-dI)²=N[d²+(2alpha-1)d+alpha], whose d² coefficient is x+2alpha-1/2. The principal square (lambda²-d)² has d² coefficient (2alpha-1)²+2alpha²+4alpha(1-alpha). Subtracting yields (2). Equation (1) suffices through the odd-square rounding.

Write rho=tr A³/(Nd) and P(z)=z²+z-(d-1). The preceding signed_fifth_cap.md establishes
 Psi=d^(-7/2) sum_{z != lambda} z P(z)² >= -o(1);
 if rho→0, limsup Psi <= 1/(2sqrt(2)).                       (3)
For context, F=J-P(A) has positive entries only on missing nonedges with no common neighbor and negative entries only on triangle edges and the high diagonal. There are no original edges between opposite supports in one column. Thus tr(AF²)>=0. The positive support size p_v=N-1-d²-du_v-h_v+q_v, where h_v counts high neighbors and q_v counts incident triangle edges. With rho→0, p_v<=d/2+O(1)+q_v gives sum p_v^(3/2)<= (1/(2sqrt(2))+o(1))d^(7/2). The induced-edge bound on a C4-free set and the matching negative part give the cap. The prior proof controls the nonregular centering error by O(d³), so (3) holds for irregular graphs too.

## 2. Exclude a one-sign cubic; density quantization

Pass to subsequences so normalized multiplicities converge. If M=o(N), the singleton dominates and (1) implies e²=d+O(sqrt(d)); its contribution to trace/(N sqrt(d)) tends to ±1, contradiction. If K=o(N), the cubic dominates; each root has square d+O(sqrt(d)), so its three signs have nonzero sum, again contradiction. Exceptional roots contribute o(d) to trace and o(d^(5/2)) to E. Thus M,K are both bounded below by positive multiples of N along every such sequence.

Each of the four roots has the form z_i=sigma_i sqrt(d)+c_i, sigma_i in {±1}, c_i=O(1). Pass to convergent offsets and fixed signs. Leading trace gives the cubic's sign sum opposite the singleton sign, and K/M→j, j either 1 or 3. M/N→1/(3+j).

If j=3 the cubic has one sign. The centered variance of its three roots is at most the sum of squares of their offsets. By (1) that sum has limsup at most (6/4)*(3/2)=9/4. But any irreducible monic integral cubic with three real roots has centered variance at least 8/3: shift all roots by an integer so their trace t is in {-1,0,1}. Their product is a nonzero integer, so their sum of squares is at least 3 by AM-GM. Subtracting t²/3 gives at least 8/3. This contradicts 9/4<8/3. Hence j=1, cubic mixed-sign, M/N,K/N→1/4.

Let sigma be the singleton sign, a its limiting offset, b the limiting offset of the unique cubic root of sign sigma, and c,e' those of the other two cubic roots. The sum C of the four actual roots is an integer (cubic trace plus integral singleton). Their signs cancel so C is bounded; pass to fixed C. The centered second trace sum is N alpha+d-lambda²=O(d²); after division by N sqrt(d), it gives a+b=c+e'=C/2. Since tr A=0, tr A³=sum z(z²-d). The principal term divided by Nd tends to 1; for nonprincipal roots z=s sqrt(d)+c_z, z(z²-d)=2d c_z+O(sqrt(d)). Consequently
 rho→1+C/2, so C in {-2,-1,0}.                               (4)
If alpha→a0, (1) and (3) give
 S+O=3/2-2a0, Psi→sigma*(S-O),                              (5)
 where S=a²+b², O=c²+e'². In deriving the latter, the leading signed sum is (1/4)sum sigma_i(2c_i+1)²; both its constant and linear terms vanish by the sign and second-trace equalities.

If dist(sqrt(d),Z)<=1/32 and C=-2, the singleton offset differs from some integer by at most 1/32, giving |a+1/2|>=15/32. Because b=-1-a, S=2(a+1/2)²+1/2 and S-O=2S-(3/2-2a0)>=97/256>3/8. Negative singleton sign violates the nonnegative signed fifth moment. Positive sign violates the rho→0 cap, which is <3/8. This proves statement 2, and also eliminates C=-2 for every fixed shift d=h²+ell.

## 3. Exact parity and the remaining limit profiles at fixed shifts

Fix ell in Z, let d=h²+ell. For large h, e=sigma h+a with a a bounded integer; pass to a fixed integer a. It is also the limiting offset since sqrt(d)-h=O(1/h). Write t for the cubic trace and W2 for its second power sum. Put V=W2+e²-4d, an integer. Let delta=K-M. Zero trace gives M C+delta e+lambda+exception_trace=0, so delta/d^(3/2)→-C/(4 sigma). The centered second trace gives
 M V+delta(e²-d)+exception_second_residual=N alpha+d-lambda².
Since e²-d=2 sigma a sqrt(d)+O(1), delta=O(d^(3/2)), and the exception residual is O(rd), V is bounded. Pass to fixed V and divide by d²:
 V=4a0-4+2C a.                                               (6)
The cubic's integral second elementary coefficient gives W2 congruent t modulo two, and e² congruent e modulo two. Thus V congruent C modulo two. Since a is integral, (6) implies 4a0 is an integer of parity C in [0,2].
* C=-1 forces a0=1/4. Then S+O=1, a+b=-1/2. The only integer a consistent with S<=1 is 0. Thus S=1/4,O=3/4 and (3),(5) force sigma=-1.
* C=0 forces a0 in {0,1/2}. Now S=2a²<=3/2 forces a=0, so S=0,O>=1/2 and again sigma=-1.
In both cases e=-h exactly. V and C have precisely the three possible values
 (C,V,a0)=(-1,-3,1/4), (0,-4,0), (0,-2,1/2).                (7)
This is a limit classification, but all integral quantities fixed here are eventually exactly those values along the chosen subsequence.

## 4. Newton residual and the odd-root / nonzero-trace contradictions

Write W=V+4ell, so the cubic second power sum is 3h²+W and its trace is h+C. Let the cubic third elementary coefficient be -h³+X, X integral. Its fourth Newton power sum is t⁴-4t²p+2p²+4tq with p=(t²-W2)/2, q=-h³+X. The exact cubic residual relative to h² is
 R_h=W4-2h² W2+3h⁴
     =2W h²+4(h+C)X+(-2C³+2CW)h-C⁴/2+C²W+W²/2.           (8)
The relative-to-d cubic residual is R_d=R_h-2ell W+3ell²; the singleton residual is ell².

Use the exact trace and count:
 (4h+C) M=h(N-1-r)-lambda-exception_trace,
 delta=(M C+lambda+exception_trace)/h.
Since r=o(h), exception_trace=O(rh)=o(h²), lambda=O(h²), N=h⁴+O(h²), these give
 M/N=1/4-C/(16h)+O(h^(-2)), delta/N=C/(4h)+O(h^(-2)).
The second trace equation in Section 3 now yields
 alpha=1+V M/N-ell delta/N+o(1/h)
      =a0-C W/(16h)+o(1/h).
Here lambda²/N=1+O(h^-2), and exception_second_residual/N=O(r/h²)=o(1/h).
By (1), M R_d+K ell²+exception_energy=(3/2-2alpha)d³+O(d²), with exception_energy=O(r h⁴)=o(h⁵). Divide by M and replace d by h²+ell:
 R_h=(6-8a0)h²+[(6-8a0)C/4+CW/2]h+o(h)
     =(-2-2V)h²+(-C/2+2C ell)h+o(h).                     (9)
The error includes the singleton and shift corrections O(1). The coefficient simplification uses a0=1+V/4.

If C=-1, V=-3, comparison of (8),(9) gives
 X=(5/2-2ell)h+5/8-ell/2+o(1).
This is impossible for integer X: 8X-(20-16ell)h-5+4ell is an integer congruent to -1 modulo four, yet tends to zero. This excludes the middle-density case for every fixed shift, every parity, even with r=o(h).

If C=0, compare (8),(9) instead to get
 X=(-1/2-V-2ell)h+o(1).
For odd h the leading quantity is a strict half-integer, impossible. For even h the leading quantity is integral, so equality holds exactly for large h. This proves statement 3 and reduces statement 4 to C=0 and V=-4 or -2 with even h.

## 5. Even h, exactly quadratic principal sector

Assume the only exception is the conjugate beta of the quadratic principal factor, so r=1 and T=lambda+beta is an integer. It is not a fresh assumption that beta is O(h): it is nonprincipal. The exact trace with C=0 is T=(K-M)h, giving T=h²+b0 h for bounded integer b0. Pass to fixed b0. Then
 beta=b0 h-ell-alpha+O(1/d),
 M=(N-2-h-b0)/4, K-M=h+b0.
By (8) and exact X from Section 4,
 R_d=(6-8a0)d+K0,
 K0=V²/2+(2+4V)ell+3ell².                                (10)
The equality follows by starting from R_h=(-2-2V)h²+W²/2, then subtracting 2ell W and adding 3ell². Using tr A², now with both conjugates removed, gives
 alpha=[M V-ell(K-M)+lambda²+beta²-2d]/N
       =a0+(2a0+b0²-5/2)/d+O(d^(-3/2)).
Indeed M/N=1/4+O(h/N), the delta term is O(h/N), and lambda²+beta²=d²+(2alpha+b0²)d+O(h). This justifies replacing alpha by a0 in the coefficient.

Let eps=d mod 2=ell mod 2 for even h; x=eta-eps/2. Substituting the last expansion in (2) gives
 E=(3/2-2a0)d³+(x+7/2-2a0-2a0²-2b0²)d²+o(d²).
On the other hand E=M R_d+K ell²+(beta²-d)², and M=d²/4+d/8+O(h), K/d²→1/4, beta²/d→b0². Using (10), comparison of d² coefficients yields
 x+7/2-2a0-2a0²-2b0²=(6-8a0)/8+V²/8+(V+1/2)ell+ell²+(b0²-1)²,
 hence exactly
 b0⁴=x-1/4+3a0-4a0²-(V+1/2)ell-ell².                     (11)
With a0=0 or 1/2 the nonintegral part from -1/4+3a0-4a0² is respectively -1/4 or +1/4. Since x=eta-eps/2, ell+eps is even, and V,ell,eta are integers, all the remaining terms in (11) are integral. The left side is integral. Contradiction. This proves statement 4 at every fixed square shift.

## Verification scope

CubicSingleton.lean formalizes the integer norm, centered variance, trace-density classification and strict signed fifth moment margin. CubicSingletonSquare.lean and CubicSingletonShifted.lean formalize parity, exact Newton residual, coefficient identities and the rounding contradictions. Full spectral extraction and asymptotic graph theorem are mathematical proofs, not end-to-end Lean proofs. The graph controls are genuine small C4-free graphs; the synthetic scalar profiles and symbolic coefficient expansions are not graph realizations. No full large near-band witness is claimed. The source, exact audit results and actual strict-checker receipts are separately recorded. No comprehensive external novelty or unrestricted forbidden orders are claimed.
