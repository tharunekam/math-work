# How many primes can fixed rational-function recipes cover?

Fix positive m and P and consider primes p=1+Pk. A recipe supplies exactly h positive integral denominators by rational functions of k over Q. Repeated denominators are allowed. Let the coverage of a finite list of recipes be its relative natural density among those primes.

## Every individual bank has a density

EgyptianFormulaPeriodicity.lean gives one modulus D and one threshold for the bank's entire hit set. For each of its successful index classes r mod D the corresponding primes lie in the class 1+Pr mod PD. By the fixed-modulus prime number theorem, the relative density is the number of successful r with gcd(1+Pr,PD)=1, multiplied by phi(P)/phi(PD). The hit criterion also handles removable poles, signs, and legal positive integral values. If every tuple has fewer than m terms, the entire eventual prime class 1 mod PE is missed for some E≥1. Its relative density is phi(P)/phi(PE)>0.

To see periodicity, divide each rational function's numerator polynomial by its denominator over Q. At sufficiently large integer arguments, an integer value forces the proper remainder to vanish there. The resulting equality with a polynomial either holds identically or occurs only finitely often. For an exact polynomial, evaluation at congruent inputs differs by an integer modulo a common coefficient denominator. Its sign is eventually constant. Clearing the Egyptian equation for the positive denominators gives one defect polynomial. Its zero set is finite or the whole line. These statements are simultaneous for the finite bank.

## Exactly two terms

For m>2 and p prime to m, two terms are possible exactly when p is minus one modulo m. Write (mx−p)(my−p)=p². Both factors are positive; their possibilities are 1,p,p². A factor 1 gives m dividing p+1. If both factors equal p then m divides 2p, impossible because m is coprime to p and exceeds 2. The covering pair on the permitted class is x=(p+1)/m, y=px. Thus the maximum is attained. It is zero if gcd(m,P) does not divide 2; otherwise it equals phi(P)/phi(lcm(P,m)). For h=1, m>1, coverage has density zero. For h≥m the exact dyadic bank covers every index.

## Three terms and more

For every m,P the supremum at three terms is one. Write L=lcm(1,...,m), and choose a finite set Q of primes exceeding m, coprime to P, congruent to minus one modulo L. For each residue f in [1,m] and each q in Q take the fixed rational polynomial triple

    x=(p+f)/m,    t=(q+1)/f,    y=t p x,    z=t p x/q.

At a prime p coprime to mP times the product of Q, precisely one f makes x integral, namely f congruent to minus p modulo m. For this f, t is a positive integer, q is coprime to mtp, and z is integral precisely when p equals minus f modulo q. At any hit the exact identity is m/p=1/x+1/y+1/z. Fixing each admissible class modulo lcm(m,P), CRT gives one successful reduced class among q−1 options for each q. The bank's exact complementary relative density is the product over Q of (1−1/(q−1)). The sum of reciprocals of primes minus one modulo L diverges, so finite banks approach density one. The primes q dividing mP and primes at which a displayed rational denominator vanishes are finite exceptions. For any h>3, repeated subdivision 1/y=1/(2y)+1/(2y) pads the recipe to h without affecting the conclusion about the supremum.

Together with the missed progression this distinguishes the supremum from attainment for 3≤h<m. Even a bank chosen for arbitrarily high coverage leaves a complete positive-density progression of legal prime inputs without a hit. The argument is about evaluation of a fixed finite bank. General exceptional-set estimates for unrestricted Egyptian representations are much stronger and have a separate history.

## Exact finite replay

For m=5 and P=20 one can use the smaller class of primes q=3 mod 4 since f=4 throughout. At Q={3,7,11,19,23}, the index period has 100947 elements and 47520 admissible prime classes. The bank covers 31455 and misses 16065, giving relative density 233/352. The replay checks every period element, 3,523,500 direct two-term denominator trials over 14,686 prime/numerator pairs, and 8,375 exact integer three-term identities for 3≤m≤24, p≤5000.

The modular identity and necessity for two terms are in EgyptianPrimeCoverage.lean. The PNT/CRT density argument is given above. The pinned Lean run is tracked independently from the arithmetic replay.

## Sources

- Z. Rudnick, *Primes in arithmetic progressions: fixed modulus*, fixed-modulus PNT, https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf
- A. Sutherland, MIT 18.785 Lecture 18, Dirichlet's theorem and reciprocal-prime density, https://math.mit.edu/classes/18.785/2018fa/LectureNotes18.pdf
- *Exceptions to the Erdős–Straus–Schinzel conjecture*, overview and Theorem 1.3 on the unrestricted exceptional set, https://math.dartmouth.edu/~carlp/ESS-ExceptionsV9.pdf
