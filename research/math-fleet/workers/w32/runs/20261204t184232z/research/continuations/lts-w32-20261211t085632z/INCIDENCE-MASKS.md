# Consecutive-layer incidence masks and distributed buffers

Research only. Run lts-w32-20261211t085632z. Pinned input 401708b0382edca021e88aa33f006ff75a6ba97a. Foreground generation 131 remains the owner; this disjoint construction checkpoint does not acquire the exact-root lease or change aggregate Lean/checker files. No official root acceptance.

## Equal norm incidence graph, at every pin in both colors

Let k=2d+1>=3. Choose disjoint nonempty split-prime products R,S, Q0=RS, and distinct auxiliary split primes l_j outside Q0. Choose Gaussian integers gamma_j by CRT, each 1 mod Q0 and mod every l_i except l_j. At l_j its selected/complementary split components are (0,1). Set

    z_j = -conj(gamma_j) prod_{i!=j} gamma_i,
    H² = N(z_j) = prod_i N(gamma_i),
    w_j(q) = (z_j+1)/q, q in {R,S}.

All w_j are integral and zero mod Q0/q. At l_j, z_j has split components (-1,0), every other z_i has (0,-1); the first component detects membership in any subset sum, so all subset sums of the z_j are distinct. Let I and J range over consecutive subset layers of sizes d,d+1, each of size N=binom(k,d). Use scalar sets

    X_I = 1+q sum_{i in I}w_i = d+1+sum_{i in I}z_i,
    Y_J = q sum_{i in J}w_i = d+1+sum_{i in J}z_i.

They are disjoint; every incidence I⊂J with J\I={j} has X_I-Y_J=-z_j. Thus every pin on both sides has d+1 designated neighbors at one actual label H², giving N(d+1) actual mixed edges at that label.

Every local edge has signed difference c in {-1,0,1}^k with sum -1. Conversely each such vector occurs: with u positive and u+1 negative entries, add a common subset of size d-u from the 2(d-u) zero entries. At l_j the actual norm of sum c_i z_i is c_j(sum_{i!=j}c_i)=-c_j(1+c_j); it is nonzero iff c_j=1. Hence actual local palette >= sum_{u=0}^d binom(k,u)=2^(k-1). No claim that a small arithmetic fingerprint implies a small palette.

Generically the exact local palette is

    L_k = 1 + sum_{u=1}^d binom(k,u)binom(k-u,u+1).

All negative singleton vectors share H². If two squared-label polynomials in the gamma coordinates were identical, specialize gamma_j to independent unit complex numbers exp(i theta_j). Fourier coefficient at exp(2i(theta_i-theta_j)) identifies c_i c_j for each i!=j. Linear independence follows by integration over the torus. A support of size >=3 is recovered with all signs up to simultaneous reversal from these products; sum -1 fixes the sign. Support size 2 is impossible. Thus aside from two singleton profiles, distinct profiles give nonzero polynomial differences. Finitely many such polynomials can be avoided in the prescribed CRT classes by a sufficiently large product grid (successive univariate root bounds). The grid may be placed in arbitrarily large boxes with gamma_1 near the real direction and gamma_2 near angle pi/4 and all magnitudes comparable, so H→infinity and |z1-z2|>=H. The finite experiments attain the formula without this extra generic-lift search.

## Balanced integer embedding with two variable rational moduli

Choose b>=3 split buffer primes outside R,S and the auxiliary primes, with product T; Q=Q0 T. All m=2^omega(Q) orientation words occur. Assign q_h=R or S by the first buffer bit. Let U_h be the product of the selected Gaussian factors over q_h, W_h the product of selected squares over Q/q_h, V_h=U_h W_h. Then N(V_h)=Q²/q_h. Choose w0 with conj(U_h)w0=-1 mod U_h (unit coefficient), using a nearest Gaussian representative of modulus <=sqrt(q_h/2). Put

    C_h=q_h W_h(w0+U_h ell),
    A_h(I)=C_h+V_h X_I, B_h(J)=C_h+V_h Y_J.

At p|q_h, A is in the selected square ideal with complementary unit: after dividing by U_h W_h the selected component is conj(U_h)w0+1=0, the complementary component is 1 mod p. B is a rational multiple of q_h with B/q_h nonzero in the selected component. At outside main-block p, the w_j vanish mod p. The complementary components of B/W_h and A/W_h reduce respectively to q_h(w0+U_h ell) and q_h(w0+U_h ell)+U_h. At most two residues of ell are forbidden; p>=5. Fix ell0 modulo Q0/q_h by CRT. For buffers p>L=1+2Nb+mN², use ell=ell0+(Q0/q_h)a, 0<=a<L. Each forbidden complementary-component zero at a buffer excludes at most one a (unit coefficient), and each B equality with a previously chosen B point excludes at most one (nonzero translation). Fewer than L excluded. Thus B groups disjoint, A groups disjoint by distinct orientation signatures, A/B disjoint since only B is rationally zero at some target prime. Balanced n=mN.

For every mixed A_h,B_g edge, p divides the actual label iff p|q_g or h,g agree there. At matching p|q_g valuation exactly 1 (B selected component has precisely one factor, A at least two, complementary unit); matching outside q_g valuation >=2; disagreement outside q_g both components units. Supports genuinely depend on BOTH endpoints. Each target prime misses some actual label, so common spectrum gcd is coprime to Q. Finite spectra raw primitive; generally a non-target gcd can be removed by real similarity, not necessarily integral normalization.

Within each matched group, palette scaled by N(V_h)=Q²/q_h, identical for all groups of its type. At least n(d+1) genuine mixed edges share at most two global labels, and every pin has at least d+1 opposite neighbors at its type label. Including every off-group edge gives K<=n²-mN²+2L_k for generic choices. With fixed R,S,k,b, raw radius Y=O_{R,S,k,b}(Q H) by the bounded center selection; the smallest group diameter is >=Q H/sqrt(max(R,S)) when |z1-z2|>=H, by exchanging indices 1,2 in two subsets of each layer.

## Distributed opposing-ideal test, and a moderate escape

At a fixed A_h the actual label's buffer support determines the buffer word of its B endpoint. Partition B by buffer word. Let M be the product of opposing buffer primes in a class. For an equal-distance pair B0,B1 in the class, D=B1-B0 belongs to the selected square ideal at each p|M. The identity A conj(D)+conj(A)D=N(B1)-N(B0) implies that conj(D) belongs to this same square ideal (A unit there, RHS divisible by p²); hence rational p²|D. Combining gives rational M²|D. If class diameter<M², pinned labels in it are injective. Since different buffer words give disjoint actual palettes,

    K >= (n/2^b) * #{J subset [b] : prod_{j in J} p_j² > 2Y}.

In the separated regime p_j in [P,2P], fixed masks and b, Y=O(P^b), sufficiently large P makes every strict-majority subset injective. For odd b, K>=n/2; for even b>=2, K>=n/4. Distributing the huge buffer scale alone is insufficient.

Instead fix finite R,S,k,b and enlarge CRT lifts until H arbitrarily large and phase-separated. Choose b split buffers in [H^(2/b),2H^(2/b)] by PNT in AP (avoid the finitely many other primes and exceed L). Then Q comparable to H² and raw Y=O(H³), with smallest local diameter bounded below by a positive constant times H³. Constants may depend on fixed input. Raw Y/Q²→0. For |J|<3b/4, M²=O_b(H^(4|J|/b)) is below even the smallest group diameter for sufficiently large H. The diameter test cannot certify these classes injective; only binomial tail |J|>=3b/4 can contribute (exponentially small fraction as b grows). This is a necessary-condition escape, NOT an assertion of actual collision there. For |J|>3b/4 the upper radius bound does guarantee injection.

Select R,S from successively separated growing split-prime blocks with both sums log(p)/p diverging (use existing split-prime tail-mass theorem or PNT in AP). Let b grow at least as fast as omega(RS), k=2b+1. Then log n=O(b), designated degree b+1 grows faster than sqrt(log n), and the relative diameter-certified tail is o(1/sqrt(log n)). Pick H sufficiently large separately for each finite seed. This gives real balanced, pair-dependent support, subperiod raw radius, growing incidence-degree families, not the root-scale global bound.

## Uniform free buffers: full palette transport and no amplification

Choose centers before free buffer bits: use only main factors, choose separate admissible lifts for the main words of each q type avoiding B coincidences. Choose buffers avoiding prime divisors of all finitely many stripped endpoint norms. Moderate buffers permit this because each stripped norm is O_seed(H²), so at most O_seed,b(1) of its prime divisors lie in [H^(2/b),2H^(2/b)]; PNT in AP gives arbitrarily many primes there. Distinct buffer words separate points via their orientation signatures; same word cancels common buffer factors. Let t=b-1, n0=2^(omega(RS)+1)N. The t free buffer bits multiply the base colors by equal-norm factors G_eta, so complete n=2^t n0 palette K<=3^t n0², by counting every base edge and every actual signed difference. Conversely the 2^t absolute gap classes have disjoint actual supports. Choose a layer pair for each, with balanced n0-point subconfiguration; K>=2^t F(n0). This is application of the prior no-amplification principle, not a new universal obstruction. In finite cases all lifts a=0 and every pinned palette is exactly n-d (minimum n-d, and every pin has a d+1-fold label). The exceptional label alone covers only (d+1)/n opposite points per pin.

## Verification and limitations

Six exact cases, 1,625,088 full mixed distances independently replayed with integer dot-product expansion, 8,420,352 exact support tests, 4,210,176 matching valuation tests, 19,564 auxiliary decoder checks, 2,904 local profile checks, 7,552 designated incidence edges. Same-worker separate implementation, not external review. All raw spectra primitive, strictly subperiod, and local formula exact. Four moderate cases n=96,320,1120,384: K=4814,53482,654852,67634, local L_k=4,41,351,4; every pin in both colors has degree at least 2,3,4,2 at the type label. Only one of eight buffer words is certified injective by radius test; remaining seven fail the diameter condition even in smallest group. Separated controls n=96,320 have IDENTICAL complete palettes, four of eight certified words; controls not equal-radius. Actual finite palettes far above root scale. Finite buffer primes certified by Proth theorem; asymptotic proof uses PNT in AP, not infinitude of Proth primes. Prime seeds, lift choices, quotas and schedules selected by worker; no global optimization or asymptotic raw gcd=1 theorem. No full proof, official checker, authenticated site ownership, publication. Candidate Lean identities uncompiled while foreground owns aggregate. Prior clean 662-declaration receipt at 401708b0382edca021e88aa33f006ff75a6ba97a rechecked from actual job 149832785305, run 48740941825, source SHA256 73cb979876a93ff600cf5ffcc2c60948cd9aa0807e414df78d975e558bb073fa, no Lean diagnostics, compiler/research rc 0. Artifact ZIP not independently downloaded. The root and all-n/fixed-proportion epsilon/H criterion remain unresolved.
