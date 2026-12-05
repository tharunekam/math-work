# All common odd divisors on the two-index Fibonacci rectangle

Fix k≥2 and b≥0, put v=12k and n=F_v+F_b². Write A=F_v−F_s and C=F_b²−F_t² for 0≤s≤6k, 2≤t≤3k. Keep candidates D=A+C that are odd. In the sector where s is even and t≡b mod 2, the following test is **necessary and sufficient** for gcd(A,C) to have an odd prime divisor.

1. The elementary prime 3 hits precisely when 4|s and (4|b if and only if 4|t). This applies to the entire rectangle without parity restrictions.
2. In the sector above, also test every prime index ℓ≥5. It hits when t≡b or −b mod ℓ and either s≡v mod ℓ, or s≡2 mod 4 and s≡−v mod ℓ.

The test is the union of these events. In particular every j<k on the fixed squared-index row t=b, s=4+12j has 3 as an explicit common factor. If b is odd, all s≡0 mod 4 and all odd t have that same obstruction. A positive proportion of the full rectangle is certified composite. General representations outside this set remain possible.

## Necessity for the actual gcd, without a restriction on prime size or rank

The Fibonacci ranks classify the elementary factors as follows. For positive m,B, F_m and F_B have an odd common prime if and only if gcd(m,B) is not in {1,2,3,6}. Indeed their gcd equals F_g for g=gcd(m,B). The four exceptional Fibonacci numbers are 1,1,2,8. Every other g is divisible by 4, by 9, or by a prime ℓ≥5. The appropriate Fibonacci number divides F_g; F_4=3, F_9=34, and F_ℓ>1 is odd. The same reasoning applies with B=0 by gcd(m,0)=m.

For Lucas numbers L_a and even B, an odd common prime exists exactly when v₂(B)>v₂(a) and gcd(a,B) is not 1 or 3. Set v₂(0)=∞. If the valuation condition fails, gcd(2a,B) divides a; any odd common prime would divide both F_a and L_a, which have gcd dividing 2. If the condition holds, write g=gcd(a,B), so gcd(2a,B)=2g and a/g is odd, B/g even. Every common odd prime divides F_(2g)=F_g L_g but cannot divide F_g, and every odd prime of L_g divides both L_a and F_B. The divisibility L_g|L_a for odd a/g is the elementary odd-multiple Lucas identity, obtained by factoring X^d+Y^d at odd d using the conjugate Fibonacci roots.

The only positive g for which L_g has no odd factor are 1 and 3. For even g, L_g≥3; it is odd when 3∤g, while when 3|g the doubling identity L_g=L_(g/2)^2−2(−1)^(g/2) gives valuation exactly 1. For odd g divisible by a prime ℓ≥5, L_ℓ>1 is odd and divides L_g. For odd g with no such prime, only powers of 3 remain; 9|g gives 19|L_9=76 dividing L_g. Finally L_1=1 and L_3=4.

For the sector, write w=(v−s)/2, u=(v+s)/2 and B_−=|b−t|, B_+=b+t. Both B values are even. The exact square identity gives |C|=F_(B_−)F_(B_+). If 4|s then A=F_w L_u, with u,w both even. For either B, the odd-index part of the Fibonacci gcd criterion is 9|w,B or ℓ|w,B for some prime ℓ≥5. Its 2-part is 4|w,B. Any Lucas contribution either is impossible, or requires 4|B since u is even. Conversely if 4|B, then 3 divides both A and C: F_v,F_s are multiples of 3 and 3 divides F_B. Thus the entire 2-part and every Lucas contribution can be accounted for by the single prime 3.

If s≡2 mod4 then A=F_u L_w, with u,w odd. For either B the two gcd criteria give an obstruction exactly when 9 divides u or w and divides B, or a prime ℓ≥5 divides u or w and B. No additional power-of-two test occurs. In both sectors the case of 9 cannot occur for odd D: it would require 3|s (since 3|v) and t≡±b mod3. Then A and C are both even by the Fibonacci parity pattern. For ℓ≥5, dividing w is equivalent to s≡v and dividing u is equivalent to s≡−v. Divisibility of one B is t≡±b. Finally, in the entire rectangle F_v≡0 mod3, F_s≡0 mod3 iff 4|s, and F_t² mod3 is 0 if 4|t and 1 otherwise. This proves the asserted iff in the sector and exact test for prime 3 everywhere.

## Density, relative to all odd candidate pairs

For z≥0 put ν_z(ℓ)=1 if ℓ|z and 2 otherwise. Define the absolutely convergent products over primes ℓ≥5

    P₀(b) = 1 − ∏ (1 − ν_b(ℓ)/ℓ²),
    P₂(k,b) = 1 − ∏ (1 − ν_b(ℓ)ν_k(ℓ)/ℓ²).

Count the union of all prime-3 obstructions anywhere and every genuine odd gcd obstruction in the factorizable sector. Its fraction among **all** parity-eligible pairs equals

    (1 if 4|b else 3)/16 + 1_(2|b) P₀(b)/16 + P₂(k,b)/8 + o(1).

Indeed D being odd depends only on the two indices modulo 3. Hence the mod-4 coordinates are equidistributed even after conditioning. The prime-3 proportion is 1/16 or 3/16 as stated. The s≡0 mod4, same-parity sector outside that event is empty for odd b and has weight 1/16 for even b. The s≡2 mod4, same-parity sector has weight 1/8 and contains no prime-3 hits. For any fixed finite set of ℓ the independent coordinates modulo each ℓ give exactly the factors displayed by the Chinese remainder theorem, independently of the mod-12 conditions.

For ℓ>Y the ordinary congruence forces ℓ≤18k because 0≤s≤6k<v and v±s≠0. Each pair of congruences contributes at most O((k/ℓ+1)²) hits. After division by the number of odd candidates, which is of order k², the tail is O(1/Y + log(k)/k + 1/k). This also shows that the error is uniform in the varying k,b residue inputs. Every hit proves compositeness for all sufficiently large k: D is positive and grows exponentially in k, A=F_v−F_s>0, and when C<0 its magnitude is bounded by F_(3k)²=o(F_v). For nonzero C, either C>0 so A<D or C<0 so |C|<D, giving a proper prime divisor. If C=0, either the witness is 3 or the even-s factorization has two factors exceeding one for all sufficiently large k in the specified rectangle.

The test outside the sector uses just the actual prime 3, so the displayed fraction is a rigorous lower bound for total compositeness and an exact count of this particular union. In the sector it decides the full common gcd. It does not assert that every composite residual has a prime dividing A and C separately.

## Reproducible check

The sibling ECMAScript verifier checks the iff against unrestricted Euclidean gcd of exact multiprecision Fibonacci integers at 47,645 sector inputs amongst 189,346 positive odd pairs across twenty targets, including b=0, odd/even b and t=b. It finds 22,665 positive-sector common-divisor hits. The full union certifies 32,553 composite pairs, of which 25,182 meet the prime-3 test. Larger congruence-only examples give 21.8752% at k=131,b=5 (product 21.9190%), 11.1962% at k=132,b=4 (11.1505%) and 23.4261% at k=133,b=2 (23.3677%). Product decimals truncate at prime index 20,000.
