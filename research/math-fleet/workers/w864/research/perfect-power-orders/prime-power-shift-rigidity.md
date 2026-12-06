# All shifted divisors at pure prime powers

Let k=ℓ^a>1 for any prime ℓ. A proper divisor d>1 of k⁴+1 can satisfy d≡1 (mod k) exactly when a is divisible by three. In that case put g=ℓ^(a/3). The complete list of such divisors is

    1+g⁴,     1−g⁴+g⁸.

More generally write k=vℓ^a with ℓ∤v. Set T=v for odd ℓ and T=2v for ℓ=2. Every factorization of k⁴+1 into proper factors both congruent to 1 modulo k is either the displayed algebraic pair at a cube k=g³, or obeys

    k ≤ (T+1)^(3/2) T².

This bounds the entire primary component at fixed v, with no restriction on a.

## Proof

The complementary divisor is automatically 1 modulo k. The Vieta descent in fixed-even-multipliers.md classifies these factorizations by g≥2 and k=g U_n, n≥2, with U₀=0, U₁=1, U_(j+2)=g² U_(j+1)−U_j. For completeness, writing the factors 1+kA,1+kB with A≤B gives A<k and H=(A²+k²)/(1+Ak)=(A+B)/k∈ℕ. From x²+y²=H(1+xy), for 0<x≤y, the transformed coordinate z=Hx−y=(x³−y)/(1+xy) is an integer with 0≤z<x. The transformation (x,y)→(z,x) preserves the equation and gcd. It terminates at (0,g) and yields H=g². The reverse recurrence yields the classification. At n=2 the neighboring coordinates are g and g⁵−g, producing the two stated factors. When g=1 the orbit has no term k>1.

For n≥3, consecutive U terms are coprime by the recurrence, and U_(j+1)≥3U_j for j≥1. For n=2m+1 write x=U_(m+1)−U_m, y=U_(m+1)+U_m. For n=2m≥4 write x=U_m, y=U_(m+1)−U_(m−1). The elementary addition identity U_(r+s+1)=U_(r+1)U_(s+1)−U_r U_s gives k=gxy in both cases. In the odd case gcd(x,y) divides 2 by consecutive coprimality. In the even case y=g²x−2U_(m−1), giving the same gcd bound. In both cases

    3≤g²−1≤x≤y≤g²x.

For odd ℓ at least one of x,y is prime to ℓ and therefore divides v. For ℓ=2 at least one has 2-adic valuation at most one and therefore divides 2v. Hence x≤T, g≤√(T+1) and k=gxy≤g³T², proving the bound. For v=1 we have T≤2, directly contradicting x≥3. Only the n=2 case survives, and the displayed factors are distinct proper divisors for g≥2. This also proves uniqueness.

## Fermat consequences

For a noncube pure power k=ℓ^a and any composite N=k⁴+1, any proper prime divisor p satisfies v_ℓ(p−1)<a. An order dividing k⁴ is prime to p and hence equals its order modulo p upon reduction from any p-primary component. Therefore for every base b,

    b^(k⁴) ≡ 1 (mod N)  iff  b^(k/ℓ) ≡ 1 (mod N).

This conclusion includes even N. For k=2^a, 3∤a, a prime N is 5 modulo 12; 3 is then a quadratic nonresidue and cannot pass the shortened test. Thus the single congruence 3^(k/2)≡1 modulo k⁴+1 decides composite base-three pseudoprimality for this entire unbounded family. If k is a cube, every proper divisor exceeding the same valuation limit is one of the two explicit algebraic factors; each has ℓ-adic valuation exactly 4a/3 in its predecessor.

For k=vℓ^a with odd ℓ and v∈{2,4,8}, all divisors of k⁴+1 are 1 modulo v since the order of k at every prime divisor is eight. Therefore outside the bounded k-range, and excluding the two explicit factors at cubes, no proper divisor is 1 modulo ℓ^a. In the noncube case the equivalent composite Fermat test uses exponent v⁴ℓ^(a−1). The full original existence problem remains open.

Run `node prime-power-shift-rigidity.js` for independent exact factorizations of all 117 prime-power parameters through 512, checks of all 800 proper divisors, 3132 two-sided modular comparisons, and a Lucas recurrence check on 3832 orbit terms.
