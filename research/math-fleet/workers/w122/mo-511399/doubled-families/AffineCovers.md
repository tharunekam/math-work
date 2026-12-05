# Every rational affine input in the two doubled families

For t=1,2,… and m=2,3, let b=4(t+1), c=Wₘ(t)² as in DoubledFamilies.md. Among all fixed affine formulas x=at+z with rational a,z, the only one giving positive integral square inputs for infinitely many positive integral t is x=t. The proof includes rational ordinates on quadratic covers that do not descend to rational sections. A formula may still give additional marks at isolated parameters.

## Exhaustive elimination with unrestricted slope and intercept

First take a>0. Set A=1+x, B=1+bx and C=1+cx. The degree of F=ABC in t is 2m+4. Branch points of y²=F correspond to roots of odd multiplicity. Usually they are all distinct. A collision within B or C is detected by its discriminant in t. Collisions between factors are detected by their three pairwise resultants in t. Their product, after removing constants in z and repeated factors, gives the reduced exceptional polynomial D(a,z). The only dropped factors involving a alone are powers of a. For the two surfaces the z-degrees of its distinct irreducible factors are, in the order recorded by the script,

    m=2     2, 6, 1, 1, 1, 1, 3
    m=3     2, 9, 1, 1, 1, 1, 2, 2, 3.

At fixed a>0, if z is a simple root of this reduced polynomial, F loses at most two odd branch points. For the within-factor events, each of disc(B) and disc(C) has one irreducible factor, with exponent one. A simple discriminant zero gives a unique double root. For the between-factor events, the geometric components are the lines z=−1−aτ at common values b(τ)=1 or c(τ)=1, and z=−1/b(τ)−aτ when b(τ)=c(τ). The relevant defining polynomials c−1 and c−b are separable. Two lines can coincide identically only when τ is the same and b(τ)=c(τ)=1. This happens only at τ=−3/4. On this line, absent another collision, all three individual factors have a simple root at τ, so the triple root also removes just two odd branch points. This establishes the asserted bound. In particular genus zero or one requires D(a,z) to have a multiple z-root or its leading coefficient to drop.

The script therefore takes the rational positive roots of the leading coefficients, individual z-discriminants and pairwise z-resultants of the distinct factors of D. It then specializes each of the original factors at these slopes, lists all their rational intercepts, factors F over Q and computes its squarefree part. There are four slopes and 18 tested intercept/slope pairs for m=2, three slopes and 16 pairs for m=3. The exact exceptional list up to square factors is

| m | x | Squarefree polynomial defining the cover |
|---|---|---|
| 2 | t | 1 |
| 2 | 4t+2 | 256t⁴+576t³+448t²+144t+17 |
| 2 | 8t+5 | (8t+7)(64t³+104t²+48t+7) |
| 3 | t | 1 |
| 3 | 4t+1 | 256t⁴+512t³+320t²+68t+5 |

For constant x>0, 1+cx has degree 2m and is squarefree. All critical points of Wₘ are real (direct quadratic or cubic differentiation) while Wₘ would have to take a nonreal value at a common zero of 1+xWₘ² and its derivative. Its roots also cannot coincide with the real zero of 1+bx. The resulting odd degree 2m+1 gives genus m. Negative slopes have only finitely many positive x at positive t. A negative or zero constant contributes no positive mark.

For each fixed affine formula outside the listed cases with a>0, the squarefree part has degree at least six. Clearing fixed denominators gives a hyperelliptic curve of positive genus. At integer t yielding square F, the squarefree polynomial, after multiplying by a fixed integer square, takes an integer value that is a rational square, hence an integer square. The finitely many zeros of the removed square factors cause no issue. Siegel's integral-point theorem now gives finiteness separately for every such formula. The same applies to positive constant x.

## The three quartics at positive t

For m=2, x=4t+2, take N=16t²+18t+3. The quartic exceeds N² by 28t²+36t+8 and falls below (N+1)² by 4t²−1. For m=3, x=4t+1, take N=16t²+16t+2. The corresponding positive differences are 4t+1 and 32t²+28t+4. Neither quartic is square at a positive integer t.

For m=2, x=8t+5, write s=8t+7 and G=64t³+104t²+48t+7. Then 8G=s³−8s²+13s+14. The gcd of s and G divides 14, since s is odd. If sG is a square, the positive squarefree part of s is 1 or 7. As s≡7 (mod 8), it must be 7. Thus s=7u² and G=7v² for odd positive u and integral v. Substitution gives

    16v² = 98u⁶−112u⁴+26u²+4.

The point X=98u²−37, Y=392v is integral on Y²=X³−X²−1633X+30017. The complete integral abscissae on this minimal curve, Cremona 78400bx1, are −37,−19,13,23,61. Hence u≤1, and s=7 forces t=0. The pinned database row and its SHA-256 are included in verify_affine_quartics.py. Cremona's reviewed database documentation records the independent rigorous Magma and SageMath computations. https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q

## Replay

Run all_affine_low_genus.py using Python 3 with SymPy. It emits the two JSON elimination certificates. Run verify_affine_quartics.py to verify the inequalities, integral transformation, and original row from the pinned Cremona data. A separate direct PARI exercise with 484,732 affine formulas on each surface gave the same list before the all-slope computation. A further finite search over 426,221 quadratic formulas per surface, using 1≤a≤24, |b|,|c|≤24, 1≤d≤8 and gcd(a,b,c,d)=1 for x=(at²+bt+c)/d, produces just one genus-at-most-one cover. Its x=(8t²+10t+1)/2 is never integral at integer t.
