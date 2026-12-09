# Bands nine and ten: exact arithmetic gap
Follow-up to PROOF.md and BANDS78.md, preserving their hypotheses, normalization and prior W23/W104 credits. This is not an unrestricted classification or a registered solution.

Let c=k+l-h. The large-h reduction already proved in PROOF.md applies for h>=3c+8: apart from the previously excluded sharp c=2 pair, a nonempty band forces k=l, h+c even, V=2^((h-c)/2), and
    x^2 = u*(9u-2^(c+1))*V^2+u,
    2^(c+1)/9 < u < 2^c/3, u=1 mod 8.
Put j=(h-c)/2. Here x is an integer, u positive odd, and V=2^j.

## General new obstruction for even bands
If p is an odd prime occurring to odd valuation in u, the equation implies
    (9u-2^(c+1))*4^j+1=0 mod p.
Indeed the valuation of a square is even, so the second factor must be divisible by p. Since p divides u this requires 2^(2j+c+1)=1 mod p. For even c the exponent is odd. Hence every odd-valuation prime factor of u must have odd multiplicative order for 2 modulo p. Equivalently a single even order prime in the squarefree part of u rules out this u in all even bands, with no bound on j.

If u=r^2 is an odd square, write D=u*(9u-2^(c+1))>0. Then (|x|-r)(|x|+r)=D V^2. Since the positive factors differ by 2r, and their product has 2-adic valuation 2j (D odd), one has valuation exactly 1 and the other at least 2j-1, so the larger is >= V^2/2. On the other hand |x|+r <= sqrt(D)*V+2r, by sqrt(A+B)<=sqrt(A)+sqrt(B). For sufficiently large V this is strictly less than V^2/2, contradiction. This generalizes the square-u obstruction.

## Band c=10, all h>=38
The list is 233,241,249,257,265,273,281,289,297,305,313,321,329,337. For 241,249,257,265,273,281,297,305,313,321 respectively use primes 241,3,257,5,3,281,11,5,313,3 occurring to odd valuation, whose orders for 2 are 24,2,16,4,2,70,10,4,156,2. Thus these ten are impossible. The orders are checked by direct finite multiplication, not a presumed primitive root.

For u=289=17^2, D=159817. Here V>=2^14, and |x|+17<400V+34<V^2/2. The square-u argument rules it out.

For u=329 the right side is 10 mod 11, a nonsquare. For u=337 it is 2 mod 3, a nonsquare. For u=233, 233 divides x and hence 49*4^j+1=0 mod 233. The powers of 4 have period 29 modulo 233, with exactly j=9 mod 29 satisfying that congruence. The powers of 4 also have period 29 modulo 59, and 11417*4^9+233=30 mod 59, a nonsquare. This disposes of every u. Odd h was already impossible in the large-h equal split. No residual exponential equation in band ten.

## Band c=9, all h>=35
The list is 121,129,137,145,153,161,169. The square cases 121 and 169 have D=7865 and 83993 respectively; V>=2^13 and |x|+r < 290V+26<V^2/2. For the five remaining values, the accompanying modular certificate gives j=-5 mod 443520 in each case, equivalently h=-1 mod 887040. No other residues survive. This is necessary only; the infinite congruence class is not resolved. In fact for any odd modulus the negative exponent j=-5 gives the rational-square identity D/1024+u=(3u/32)^2, explaining why local odd-modulus tests cannot by themselves rule out that congruence in all moduli.

## Exact finite bridge
For 6<=h<=37, c in {9,10}, reconstructed every positive candidate using the bounded discriminant formula from PROOF.md, and independently enumerated all smaller-coordinate odd numerators with 2<=k<=min(2h,floor((h+10)/2)), using exact modular inversion. The sole k=1 pair is the c=2 sharp pair. Both methods gave identical unordered pairs: 22,806,528 parameter pairs in the first method and 33,553,856 raw smaller numerators in the second. Nonempty counts (h,c,count) are (6,9,11),(6,10,17),(7,9,11),(7,10,5),(8,9,4),(8,10,12),(9,9,4),(9,10,2),(10,10,4),(11,9,2),(11,10,1),(14,10,1),(17,9,1). Every other checked band is empty. This is exact finite arithmetic, not a differential-uniformity test of the remaining candidates.

## Conclusion
For h>=18, under the two inverse-subfield assumptions, the earlier band-two through band-eight exclusions and the new band-nine/ten results imply c>=11 except possibly h=-1 mod 887040. After excluding the sharp c=2 pair by the earlier all-h sextic theorem, every noninverse four-uniform reciprocal pair in the nonexceptional range has combined complementary weight >= 3h+13, and one orientation has at least ceil((3h+13)/2) zero bits. In particular this holds for every even h>=18. The exceptional odd congruence retains the earlier unconditional-in-chart >=3h+9 bound. The original universal theorem remains open. These statements require the two inverse restrictions, which are not automatically established for all subfield dimensions.

The finite audit and modular certificate are ordinary exact calculations; no new Lean acceptance, publication slot, priority or upstream credit is asserted.