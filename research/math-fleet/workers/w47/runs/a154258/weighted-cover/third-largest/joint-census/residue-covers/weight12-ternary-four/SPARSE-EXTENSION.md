# Adding arbitrary powers of sparse extra primes

Let Q be any set of additional primes distinct from 2 and 3 with Σ(q in Q) q^(−1/3) ≤ 1/256. For every assignment of one residue to each odd characteristic in a finite cover, consider all normalized Fibonacci periods dividing 4·3^J·∏q^e, with arbitrary J and arbitrary finitely supported exponents e. On the four even-even index phases allowed by each parity, at least 0.2216% of positions survive for even inputs and 6.9918% for odd inputs. This includes all positive exponents of every individual prime q≥2²⁴. It also includes simultaneous arbitrary powers of infinitely many appropriately spaced primes, with every finite choice of exponents allowed. The theorem counts positions on a common finite period and gives an inverse-limit Haar bound.

## Sharpening the ternary base

At normalized conductor 4·3¹⁰, use K=108 in the exact joint core of THEOREM.md. For its 15 recognized low primes, enumerate all attained residues for 3,17,19 and bound each other prime on the uncovered complement. The 46,656 admissible positions leave at least 15,698 on the even side and 18,332 on the odd side. Scaling and removing all previously charged other groups gives 17,560,048,331 and 32,668,173,690 survivors out of 223,154,201,664. Apply the complete uniform higher ternary tail bound 45042380006601442127204/1208925819614629174706176 already established in THEOREM.md. The resulting lower bounds for arbitrarily high ternary powers exceed 4.1432% and 10.9134%, respectively. The exact arithmetic and the low-prime lists are in sparse-extension.json.

## One extra true period

Write h=T/2 for an even true Fibonacci-pair period. For h≥2²⁴ the total charge on either parity of **all primes of that exact period** is at most (6/5)h^(−1/3).

If h is odd, the matrix A^h is an involution of determinant −1, so all such primes divide the Lucas number L_h. If h is even, the matrix A^h is a nonidentity involution with determinant +1, hence −I, so these primes divide F_h. Since a nonidentity odd prime has diagonalizable Fibonacci matrix outside p=5, these implications apply to all present characteristics. Both positive integers are <2φ^h, where φ is the golden ratio. Every such prime is ≥h−1 by the split/nonsplit Frobenius argument in THEOREM.md. Therefore the number n is at most (1+7h/10)/23, since log₂(h−1)≥23 and φ^10<2^7. For h≥2²⁴ this is ≤h/32.

The unrestricted curve contribution of one prime, including a factor 9/4 for the admissible cells, is at most (9/4)·3∛128·h^(−4/3). The factor 9/4 is safe also when 3 does not divide T, because in that case no conditioning cost is needed. Since 3∛128<16, n such primes contribute at most (9/8) h^(−1/3) in this term.

The reciprocal charge is at most 108(1/(h−1)+1/(2h))(1+log h). At this size it is at most 164(1+log h)/h. For x≥2²⁴ the function (1+log x)/x^(2/3) decreases, as its derivative is x^(−5/3)(1−(2/3)(1+log x)). At 2²⁴ the ratio is less than 20/65536 by log 2<7/10. Thus the reciprocal charge is ≤ (3280/65536) h^(−1/3). The two coefficients sum to less than 6/5.

## All mixed period classes at once

Every new relevant h is b·3^k·n where b∈{1,2,4}, k≥0, and n>1 is supported on Q. To see this, d=T/gcd(T,6) is a divisor of the specified conductor, while h=d when 3 does not divide T and h=3d otherwise. Every q in Q is ≥2²⁴ by the inverse cube-root hypothesis, so the one-period estimate always applies.

Summing over all b,k,n, the mixed charge is at most
`(6/5) (1+2^(−1/3)+4^(−1/3)) (1−3^(−1/3))⁻¹ [∏(1−q^(−1/3))⁻¹−1]`.
The second factor is less than 5/2 and the third less than 10/3, as 2^(−1/3)<4/5 and 3^(−1/3)<7/10. For each finite subset of Q, ∏(1−q^(−1/3)) ≥ 1−Σq^(−1/3) ≥255/256. Positivity of all summands passes this same bound to the infinite product. The total loss is at most 10/255. Subtraction yields the exact final fractions in sparse-extension.json. No independence assumptions among prime residues enter the argument.

For an explicit way to choose an infinite family, take distinct primes q_i above 2^(3(i+9)) for i=0,1,2,…; their inverse cube roots sum to at most 1/256. More generally the proof works when the displayed Euler-product excess itself is sufficiently small.

The finite sharpener is an exact recomputation from the sources in this directory and 740da6a6e2c5ddc0e3af2a2f9f849f4a430ad3d7. Run `node sparse-replay.mjs` next to replay.mjs, core-input.json and receipt.json. The program reads the existing finite catalog and independently enumerates the low grid before transferring the bounds.
