# The least reverse multiplier at divisor four and the sieve from the reverse condition

The registered nested hypothesis excludes every positive pair `s,d` with `d | s*p+1` and `5*s | p+d`. The claims here use only this reverse exclusion. The original Egyptian-fraction conjecture remains open. The finite arithmetic reductions are in `NestedReversePrimeRoots.lean`. The analytic consequences below use the classical results linked in the last section. They are pen-and-paper proofs.

## The exact distribution at divisor four

Let P be the primes congruent to 1 modulo 278460 that pass the 25 original masks in `NestedFiniteBankEscape.lean`. P is a nonempty finite union of reduced classes modulo a fixed integer M supported on primes at most 127, apart from finitely many primes dividing M. The class 1 is admitted everywhere. The prime number theorem in arithmetic progressions gives P a positive relative density among the primes.

For p in P, write y=(p+4)/5. Divisor four works with positive multiplier s exactly when s divides y and s is 3 modulo 4. Every integer 3 modulo 4 has a prime divisor 3 modulo 4. Thus the least such s is the least prime q=3 modulo 4 dividing y. Original mask arithmetic eliminates all q≤127. For q>127, the clause q|y is the single reduced class p=−4 modulo q.

For any finite set of eligible q, CRT lifts every fixed admitted reduced class modulo M to as many reduced classes as the product of q−1. Each target class −4 has one of those q−1 choices. The prime number theorem in each fixed progression gives exact independent success probabilities 1/(q−1). In particular, define T(B) as the relative density within P for which no s≤B works. Then

    T(B) = product over 127<r≤B, r prime and 3 modulo 4, of (r−2)/(r−1).
    P(least multiplier = q) = T(q−1)/(q−1).

The mass for q=131 is 1/130, for q=139 it is 43/5980 and for q=151 it is 5891/897000. The three factors give a total of 2,691,000 reduced classes. Direct enumeration assigns 20,700, 19,350 and 17,673 respectively, leaving 2,633,277. Even B=1,000,000 leaves about 0.59178392075 of the limiting prime population. These are limits with B fixed before the height of p tends to infinity.

Mertens' theorem for the progression 3 modulo 4 gives T(B) asymptotic to C/sqrt(log B), with C strictly positive. Indeed the ratio of each factor (r−2)/(r−1) to (r−1)/r is 1−1/(r−1)^2, whose infinite product converges to a positive number. Hence the total mass is one and the set of p in P with no witness at d=4 has relative density zero. Nevertheless every fixed cutoff leaves positive relative density. In the limiting least-multiplier distribution every positive power moment of the multiplier is infinite. For a positive exponent b the moment of (log q)^b is finite precisely for b<1/2, by integration of the tail.

## Every fixed logarithmic power from the reverse exclusion alone

Fix a finite set D of distinct positive d congruent to 4 modulo 5. Set L to the least common multiple of 5 and all d in D. Discard the finitely many input primes dividing L, then fix a reduced class p=a modulo L with a=1 modulo 5. The registered inputs belong to these classes. Take a sieving prime q larger than max(D), |D|+1 and 5, with q not dividing L. If qa=−1 modulo d and p=−d modulo q then d divides q*p+1. Also q and 5 both divide p+d and are coprime, giving 5q | p+d. Thus the single prime multiplier s=q violates the reverse exclusion. This implication is formalized as `reverse_witness_of_prime_root`.

For each q the forbidden residues −d for matching d in D are pairwise distinct, and none is zero. If input primes p>sqrt(X) are being counted, the residue zero can also be forbidden for every sieving prime q≤sqrt(X). Let ν(q) be 1 plus the number of matching d. The bounded function ν(q) depends only on q modulo L outside a finite set. Each fixed d is matched in precisely the one reduced progression q=−a⁻¹ modulo d. Mertens' theorem in the finitely many progressions therefore gives

    product over q≤z of (1−ν(q)/q)⁻¹  ≍_D  (log z)^κ,
    κ = 1 + sum over d in D of 1/φ(d).

Here and below primes omitted at the beginning change only the finite constants. One can apply the arithmetic large sieve directly to the integers p in [1,X] in this fixed input class. For Q=floor(sqrt X) its upper bound is (X+Q²)/H(Q), where H(Q) sums the squarefree weights product of ν(q)/(q−ν(q)) over m≤Q. To lower-bound H(Q), put y=Q^η and take the full product of weights over subsets of primes at most y. Under the corresponding product probability each q is included with probability ν(q)/q. Thus the expected log m is at most (|D|+1) times the sum of (log q)/q up to y, which is O_D(log y). Choose the fixed η>0 small enough that this mean is at most half of log Q. At least half of the product mass then contributes m≤Q, by Markov's inequality. Consequently H(Q) is at least a positive constant times (log Q)^κ.

Summing over the finitely many input classes and adding p≤sqrt(X) gives O_D(X/(log X)^κ) surviving primes. The sum of 1/φ(d) over d=5j−1 diverges, since 1/φ(d)≥1/d. For each fixed A one can therefore fix one finite D and obtain O_A(X/(log X)^A). Relative to all primes, or relative to the positive-density set P, this is O_A((log X)^(1−A)). The constants depend on the chosen finite bank. The proof imposes no uniformity in growing D. Composite moduli d need no extra compatibility condition because a is a unit modulo L and congruence to −a⁻¹ modulo d always specifies a reduced class.

For D={4,9,14,19}, the incremental exponent is 8/9. Complete enumeration at the fixed divisor modulus 4,788 checked all 1,679,616 reduced input/prime-class pairs. The histogram of the count of matched divisors has frequencies 425, 620, 222, 28, 1 for 0, 1, 2, 3, 4 matches, independently of which of the 1,296 reduced input classes is chosen. The program separately checked 1,037 genuine discharges for p≤100,000 and q≤191. Run `python check-reverse-distribution.py` to reproduce all finite numbers.

## Analytic references

- The prime number theorem in arithmetic progressions, for fixed modulus. [University of Maine analytic number theory notes, chapter VII](https://bpb-us-w2.wpmucdn.com/faculty.umaine.edu/dist/1/19/files/2022/08/analyticnumbertheory.pdf#page=85).
- Kenneth S. Williams, *Mertens' theorem for arithmetic progressions*, Journal of Number Theory 6 (1974), 353–359, Theorem 1. [Author's article](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
- The arithmetic large sieve, with the squarefree denominator H(Q) used above. [EPFL, arithmetic large sieve, Exercise 1](https://wiki.epfl.ch/tan-tnt/documents/TNT%202014-2015/Sheet%203.pdf).
