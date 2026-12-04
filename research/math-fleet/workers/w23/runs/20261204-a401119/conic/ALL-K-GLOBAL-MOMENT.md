# Exact full derivative second moment for every opposite-bit norm monomial

In the finite field E=GF(q²), q=2^m, m≥1, let e=q+2^k+1 with k≥1. For b in E let D_b be the number of x with (x+1)^e+x^e=b. Set g=gcd(k,m), H=GF(h) with h=2^g, and r=m/g. Then

    sum_b D_b^2 = 4q^2                              if m odd;
                  4q^2 - 2hq                        if m even and r odd;
                  4q^2 - h(h+1)q                    if r even.

Consequently, for m odd, differential uniformity at most 4 is possible only when the normalized derivative is exactly four-to-one on its image: sum_b D_b(4-D_b)=0 with each summand nonnegative. For an arbitrary nonzero increment the same holds by scaling. The theorem addresses all k at once; e need not be reduced, and the calculation does not require a permutation. Repeated exponents when k=m or k≡0 modulo 2m cause no exception.

## Algebra on affine trace lines

Write K=GF(q), s=2^k, F for x->x^s, and T=x+x^q. For x in E the derivative is
    D(x)=(T+1)x^s+x^(q+1)+(T+1).
For a base-field displacement u∈K the derivative changes by the binary-linear map
    A_T(u)=(T+1)u^s+u²+Tu.
Its relative trace is G(T)=(T+1)T^s. Choose any z∈E with z+z^q=1, and put c=z²+z∈K. The polynomial X²+X+c is irreducible over K since its roots z and z+1 are not in K. Thus tr(c)=1 for the absolute trace tr:K->GF(2). Choose Tz as origin in each line. For arbitrary T,S∈K with G(T)=G(S), d=T+S, the two origin derivatives differ by exactly d²c+d; the equal-G terms multiplying z^s cancel.

Consider ordered distinct T,S with G(T)=G(S). Put d=T+S and t=T/d. Expansion and d≠0 give T^s=(T+d+1)d^(s-1), or equivalently d^(-1)=t^s+t+1. Every t with nonzero denominator yields one ordered pair (T,S) and vice versa. On K the fixed field of F is H. The image of v->F(v)+v is exactly the H-relative-trace-zero hyperplane: its kernel is H, its image is in trace zero by telescoping along the generator F, and relative trace is surjective for finite separable extensions. Therefore the number B of ordered distinct equal-G pairs is q when r is odd, q-h when r is even (the excluded equation has right-hand side 1).

## Complete cross-slice collision classification

The absolute trace pairing is nondegenerate. For a given T, the orthogonal complement of A_T(K) contains y iff
    y(T+1) + y^(s/2) + (yT)^s = 0.                 (1)
Indeed tr(y h²)=tr(y^(s/2) h^s), tr(yT h)=tr((yT)^s h^s), and h->h^s is bijective. For distinct equal-G T,S any common nonzero annihilator y has z0=y d satisfying z0^s=z0 by subtraction in (1). Thus z0∈H*. Substitute y=z0/d into (1), multiply by d^s, and cancel z0. Using the equal-G relation for T^s, what remains is
    d^s=(z0^(s/2)/z0)*d^(s/2).
As d≠0 this gives d^(s/2)=z0^(s/2)/z0; squaring gives d^s=z0^s/z0²=z0^(-1). Since z0 is fixed by F, this implies d=z0^(-1)∈H*. Conversely if d∈H*, taking y=d^(-2) verifies every step in reverse. Thus the common annihilator is exactly {0} if d∉H, and exactly {0,d^(-2)} otherwise. This remains true for s=2.

For d∉H, A_T(K)+A_S(K)=K, and each fixed offset has q input-pair preimages under the binary linear map K²->K. These ordered slice pairs contribute q each. If d∈H*, the sum is a hyperplane; the affine-origin offset d²c+d belongs to it iff tr(d^(-2)(d²c+d))=0 iff tr(d^(-1))=1. Those pairs contribute 2q, and the other such pairs contribute zero.

When d∈H*, d^(s-1)=1, and the equal-G relation simplifies to T^s+T=d+1. If r odd, only d=1 occurs, with exactly h choices of T; their obstruction is tr(1)=m mod 2. If r even, every d∈H* occurs, each with h choices of T, and tr(d^(-1))=0 throughout H. So the number of exceptional direction pairs is h for r odd and h(h-1) for r even; all are active precisely when m is odd.

## Whole-field moment

Switch the order in sum_T |ker A_T|. The displacements u=0,1 satisfy the equation for every T. For u∉H the coefficient u^s+u of T is nonzero, hence exactly one T works. For u∈H outside {0,1}, u²+u≠0, hence none work. Thus sum_T |ker A_T|=3q-h. Each trace line contributes q|ker A_T| to the equal-output pair count inside that line. Add the distinct-line contributions: start with qB, subtract q per exceptional pair, add 2q per active exceptional pair. The three cases simplify to the asserted formula. These calculations count ordered pairs x,y with D(x)=D(y), which is identically sum_b D_b².

## Exhaustive fixed-polynomial verification

Independent code evaluates the derivative directly in binary polynomial models, checks every output, diagonal pair count, relative trace identity, each ordinary and exceptional line intersection, all direction cardinalities, and the final closed moment. All m=1..8, k=1..2m (72 tests) passed. Different k values test all three cases and all possible relative-degree parities at these degrees. CJS source f472763234d2a6122cf0a533f5489512c7ae024c; exact JSONL d712e037ce2cbefdf95dabecbd42008eb1984861. Specialized k=3, m=3 gave 256, m=6 gave 11776. This finite validation is not a Lean receipt or a proof of the all-exponent classification in OEIS A401119.
