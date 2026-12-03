# Independent review of fixed finite-prime filter sharpness

**Result: PASS, with no source correction requested.** The complete ordinary
proof establishes the stated fixed-progression theorem and finite-prime
corollary. No numerical scan or previous arithmetic audit was repeated.

## Exact carry-preserving injection

For a modulus M>=2 coprime to seventeen, a positive multiplicative period T
exists. The representatives b_rho=sum(i<rho)17^(Ti), 0<=rho<M, have digits
only zero and one, represent rho modulo M, and are strictly below17^B for
B=T(M-1). The largest occupied position is belowB; this proves the exact
bound used in the note, including the empty representative.

Both potentially additional terms in the checked block identity vanish:
V17(b_rho)=0, and2*b_rho+1 has residue one or three modulo seventeen. The
identity therefore preserves the low block's carry count even if doubling
that low block emits a carry into the appended block. No additional
assumption2*q<17^t is needed.

An H endpoint n=17^e*q below17^d has e<d and a unit quotient. Appending the
representative at positiond changes that quotient only at positions at
leastd-e>=1. Its unit status and its carry count e are unchanged. The chosen
residue rho makes the new endpoint congruent to the requested class a moduloM.
Reduction modulo17^d recovers n, proving injectivity.

The height constant is sufficient without another factor of seventeen:
n<=17^d-1 andb_rho<=17^B-1 imply nprime<=17^(d+B)-1. At an arbitrary
sufficiently large realX, d=floor(log17(X+1))-B makes every integer image
at mostX. Moreoverlambda^d>=lambda^(-B-1)*(X+1)^sigma, giving the claimed
fixed positive lower constant. The unrestricted H count supplies the upper
bound. Different-height images are never summed, so no disjointness across
heights is assumed. M=1 uses the identity map.

## Forcing local and whole-window payment

For each selected prime r other than seventeen, write
ell=floor(log_r19), k=ell+1 anda=max(k+ell,v_r(19!)). Thenr^a>19 and
a-k>=ell. A residue n=-1 modr^a makes the valuation of n-j exactly the
valuation of u=j+1, which is at mostell and strictly less thana.

The remainder r^a-u splits into a lowerk-digit block and a top block of
a-k digits allr-1. Each top digit creates a carry under doubling, including
forr=2 and regardless of the incoming state. The block identity's remaining
terms are nonnegative, proving every individual local governor inequality.
The same exact term valuations sum tov_r(19!) for the whole window, while
thea terminal digitsr-1 ofn yield at leasta endpoint carries. Hence the
whole window is paid at every selectedr other than seventeen.

This argument includesr>19: ell=0,k=a=1, and every shifted denominator is
already anr-unit. It also handles an empty top block. All terms are positive;
indeedr^a>19 andn=-1 modr^a force the least nonnegative endpoint to be at
least nineteen.

The finite product of these prime powers is coprime to seventeen. The
progression theorem applied to residue minus one therefore supplies the
required Theta_S(X^sigma) subset. The H family provides the seventeen-local
conditions and the intended seventeen-window failure. Conversely the full
set in the theorem lies inside the unrestricted seventeen-window failure
set, giving the matching upper bound.

## Quantifiers and remaining scope

The modulus and finite prime set are fixed before the height tends to
infinity. The constants can be extremely small and depend on that modulus;
the proof does not permit a prime cutoff growing withX. It claims neither
equidistribution with proportion1/M nor full governor membership at every
prime. EmptyS andS={17} simply produce modulus one. The family remains
incompatible with the actual R4 alignment at seventeen, since its endpoints
are divisible by17^2 and cannot have17 dividing n+1.

Reviewed note SHA256: `b29c1d84a6021b37fa35a9d4a02935d8498e25de342ca5d3271cdce8e0011eb5`.
The JSON report binds the unchanged preceding sharpness note, joint-count
theorem, checked BoundaryCarry source, and independent family review. No
Lean verdict, original priority, catalog closure, or all-prime endpoint
solution is inferred.
