import PackedWitness
/-!
Research only; W23/W104 A401119. No priority claim or registered-child filing.

Odd relative extension fold. Let F/K be a finite-field extension of odd degree h>=3,
tau the Frobenius over K, Tr the relative trace, and pi(v)=v+Tr(v).
For d=1+2^a+2^b, write A(x)=x^(2^a), B(x)=x^(2^b),
E(x)=x*A(x)+x*B(x)+A(x)*B(x), T(x)=x+A(x)+B(x).
D(x)=(x+1)^d+x^d=1+E(x)+T(x).
Assume A and B coincide on K. For nonzero u with Tr(u)=0 and
z=A(u)+B(u) != 0, and t in K,
pi(D(u+t))=pi(E(u))+T(u)+z*(t+A(t)).
Indeed A(t)=B(t), so polarization is z*(t+A(t)); z is trace-zero
and Tr is K-linear. Thus D(u+t) belongs to K iff
R=(pi(E(u))+T(u))/z is in K and R belongs to im(1+A) on K,
equivalently its trace to the fixed field of A|K is zero.
If K is exactly the fixed field of A^-1 B on F, z is always nonzero
for nonzero trace-zero u. If D(x) is in K and x is not, the tau orbit
of x has odd size >=3, and is disjoint from its translate by 1:
if tau^i(x)=x+1, then tau^(2i)(x)=x and odd order forces tau^i(x)=x.
Each orbit element and its translate have identical D(x).
Hence six distinct inputs are obtained. This is an exact criterion
for a ground-output fold, not a classification of arbitrary fibers.

For m=45,a=12,b=27,K=GF(2^15), use p=0x200000020007.
A deterministic C++ search of trace-zero elements (mt19937_64 seed
40111945) found 100 ratio-in-K hits. Exact linear elimination found
nine trace-solvable hits. First at zero-based iteration 195649:
u=12451863105883, t=21800701890906, output=31687810801595,
six inputs [26942127931393,26942127931392,31765793351801,
31765793351800,26075286780194,26075286780195].
This resolves the m=45,a=12,b=27 ground obstruction left by the
preceding quotient-packing search. The ground inverse is transferred
by x -> x^d / D(x), then the exponent is rotated modulo 2^45-1.
Embed ground field in degree 90 via p(Z^2+Z+1); alpha -> beta^2+beta+1.
The trace of alpha+1 is one, so the quadratic extension is irreducible.
Both models and both six-point ambient certificates independently
replayed using carryless polynomial multiplication; 14 separation
inverses checked. Scope: two ground residue classes and their lifts,
not a complete degree-90 classification. Lean candidates below uncompiled;
preserve queued degree28/30 and residue-retarget priority.
-/
namespace MathFleet.W104.CubicFold45
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model : packedPow 90 1064385822005551827563016291 2 91 (2^90) = 2 := by decide +kernel

def points0 : List Nat := [458289756772155305655003317, 458289756772155305655003316, 442545119590644449161453346, 442545119590644449161453347, 313606086699131679913256207, 313606086699131679913256206]
def inverse0 : Nat → Nat := invAt [(1,1),(25416707965329800230401942,311983833441863996994839127),(25416707965329800230401943,23066240908356536267790795),(132340760993102152908192300,23069000082239342120476747),(132340760993102152908192301,443053346225339248069309508),(145666365023900542007791034,311923604793765617940784680),(145666365023900542007791035,461097766810041766849754019)]
theorem witness0 : 6 ≤ diffUnif 90 134221825 := by
  have h : (points0).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 90 1064385822005551827563016291 90 134221825 442574901776878609326611346 points0 inverse0
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness0

def points1 : List Nat := [7287017823169233045133057, 7287017823169233045133056, 129449013289608043918174440, 129449013289608043918174441, 314819632498081353031419947, 314819632498081353031419946]
def inverse1 : Nat → Nat := invAt [(1,1),(131871845759725026034663400,132340742546371442281628837),(131871845759725026034663401,8557895140908836782717298),(312425577520691351048199978,91098707961296495737398),(312425577520691351048199979,314397330114671912374445400),(444253148212247717348745410,25892392837797289265903032),(444253148212247717348745411,128244994505765257937589191)]
theorem witness1 : 6 ≤ diffUnif 90 989559985781 := by
  have h : (points1).toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 90 1064385822005551827563016291 90 989559985781 146368133650787235992245287 points1 inverse1
    (by decide) (by decide) model (by decide +kernel)
#print axioms witness1
end MathFleet.W104.CubicFold45
