# Bounds for powerful fixed points and for trailing zeroes

Write D(x) for the smallest power of 10 strictly greater than the positive integer x. At a fixed point let q be the greatest prime, e its positive exponent, and s the number of primes occurring exactly once. The decimal encoding is strictly below the product of D(p)D(a) over its prime powers p^a. A recurrent improvement for its first block replaces D(p)D(a) by pD(a)+a+1, since all remaining digits encode less than one unit in that position.

For a repeated prime define R(p)=10D(p)/p². For a≥2 we have D(a)≤10p^(a−2). This follows for a≤9 immediately. For a≥10, D(a)/10≤a≤2^(a−2). Thus the multiplicative contribution D(p)D(a)/p^a is at most R(p). Among the primes below 1000, R(p)>1 precisely for 2,3,5,7,11,13,17,19,23,29,31. For p≥1000, D(p)≤10p gives R(p)≤100/p≤1/10. The product of all gains above one is therefore

    G = 10^27 / 402245102011858274169 < 2,486,047.

Every singleton factor has digit-to-value ratio 10D(p)/p≤100. Keeping the exact additional factor of the terminal block, whenever e≥2 this proves

    1 < 100^s G D(e)/(10 q^(e−2)) ≤ 100^s G e/q^(e−2).

The constant G can omit any prime known to be absent. These inequalities also hold when the terminal prime is the only prime.

## Powers of ten dividing a fixed point

Appending a positive exponent e of width L produces a number c10^L+e. For every k, 10^k divides this number if and only if 10^k divides e. For k≤L, subtract c10^L. For k>L, divisibility on either side would imply 10^L divides the positive e<10^L. Consequently if 10^j divides the fixed point, e is a multiple of 10^j. For j≥2 both 2 and 5 are repeated, so q is at least the (s+2)nd prime. Since e/q^(e−2) decreases with e≥2, a necessary strict inequality is

    q^(10^j−2) < G 100^s 10^j.

Testing each s starting at zero using exact integers and an Eratosthenes sieve gives s≥139 for j=2 and s≥2126 for j=3. These are unconditional necessary conditions, with no limit on the integer or the exponents. The program records the first candidate that the inequality alone does not exclude.

## No powerful fixed point divisible by five

Call an integer powerful when every prime factor occurs at least twice. For these integers s=0. For every exponent a (terminal or otherwise), isolating its exact width gives p^(a−2)<G a. In particular a<100 since 2^98>100G and 2^(a−2)/a increases. A powerful fixed point divisible by 10 would give e divisible by 100, a contradiction.

Suppose it is odd and divisible by 5. The missing gain at 2 reduces G to G/25. The last two digits must be divisible by 25 and odd. If e has two digits then it must be at least 25. But q≥5 and 5^23>25G/25, contradicting the exponent inequality at e=25 and all larger e. Therefore e is a single digit and must be 5. Since q is odd, 25 divides 10q+5 precisely when its last digit is 7. The sharper width bound (D(5)/10=1) gives q³<G/25<100000. Thus q is 7,17,or 37. Every possible prime factor now belongs to the original fully checked 37-smooth family (smooth_frontier.py, meet_factors.py and smooth-37.json at d0fc199e). Its complete finite enumeration excludes them. A second verifier reaches the same conclusion by a separate global width bound followed by exhaustive powerful-number factorization.

## Global powerful width bound

At most 33 primes can occur. The eleven R(p)>1 primes supply total budget G. Among the remaining primes sort the penalties 1/R(p) increasingly. The product of the cheapest 23 already exceeds G. These first 23 all have penalty less than 10 and are therefore found by sorting just the primes below 1000. There is no prime for which R(p)=1. For the largest-prime bound, a fixed point either starts at p=2, where the leading-block bound saves a factor of 3/10 or more, or omits the whole gain 25 at 2. Hence all primes with R(p)<1 satisfy p²< (3G/10)10D(p). The preliminary D(p)≤10p then implies p has at most eight digits. Substituting this absolute decimal width back yields p≤27,309,594.

The exact finite rational dynamic program sharpens the total encoded width using these bounds. For a prime with fixed digit width, an ordinary one-digit exponent attains its largest ratio at a=2 and a two-digit exponent at a=10. For the first block the same holds since (pD(a)+a+1)/p^a decreases as a increases within each digit width. Within each prime digit width replacing primes by smaller distinct primes only increases both forms of the ratio. Thus it suffices to retain the first 33 primes of every digit width. Iterating increasing primes, save the largest ratio for each total decimal width. Future factors depend only on the width and on whether the chosen prefix is empty. After prime 31 all later factors have ratio below one, so a nonempty branch with ratio at most one cannot revive. This gives an upper bound of 109 digits.

The second calculation also keeps divisibility of the prefix product by 2 and 5. It recognizes the actual last two digits from the last prime and exponent (every prime-exponent block has at least two digits). It checks divisibility by 4 for even powerful inputs and divisibility by 25 for inputs divisible by 5, together with the exclusions forced by primes missing from the support. A fixed support containing both 2 and 5 was already eliminated. For this refinement keep all primes below 100 and the first 33 primes of each last-digit class within each greater digit width, so replacements preserve the congruences. Each potential last exponent is chosen minimally within its width subject to its actual two-digit residue; interior exponents still use 2 or 10. The three resulting width bounds are 102 digits for even inputs, 67 for odd inputs prime to five, and 15 for odd inputs divisible by five.

As an independent exhaustive check in the last class, every powerful n is uniquely A²B³ for squarefree B, by classifying each prime exponent by parity. We enumerate odd A,B with 5 dividing AB and 1≤A²B³≤10^15−1. The verifier combines the actual two factorizations, checks their product and compares the ordered decimal encoding directly.
