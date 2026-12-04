# The first remaining exceptional prime as input denominator

Put \(Q=56{,}598{,}313\) and assume the largest prime dividing the two cyclic denominators \(d^2,e^2\) is exactly \(Q\). Under that hypothesis the affine input denominator \(d=Q\) cannot give a positive rational-square endpoint. This result does not address output denominators involving primes greater than \(Q\).

## Prime support

The [prime-order descent](prime-order-descent.md) says an ordinary prime \(p\ge7\) in the support must divide the order of ten modulo a higher prime in that support. The only exceptional primes up to \(Q\) above five are 487 and \(Q\). Starting with three and those two primes, close downward under prime factors of \(\operatorname{ord}_p(10)\) other than two and five. This gives the following orders; the last column uses the standard prime-power order lift proved in the descent note.

| \(p\) | \(\operatorname{ord}_p(10)\) | \(\operatorname{ord}_{p^2}(10)\) |
|---:|---:|---:|
| 3 | 1 | 1 |
| 7 | 6 | 42 |
| 11 | 2 | 22 |
| 13 | 6 | 78 |
| 23 | 22 | 506 |
| 31 | 15 | 465 |
| 127 | 42 | 5334 |
| 487 | 486 | 486 |
| 599 | 299 | 179101 |
| 56598313 | 56598312 | 56598312 |

The table is reproducible by trial division for primality and for the factors of \(p-1\), followed by modular exponentiation. In particular \(Q-1=2^3\cdot3\cdot31\cdot127\cdot599\), and \(10^{Q-1}\equiv1+8{,}959{,}218\,Q^2\pmod{Q^3}\). Hence \(v_Q(d),v_Q(e)\le1\) by the largest-prime theorem. [Order calculation](exceptional_support.py) · [Receipt](exceptional-support.json)

For \(d=Q\), the input period is \(Q-1\). The cyclic derivative period must divide this length, and hence the order modulo \(e^2\) divides it. Among the squared-prime orders in the table only those of three and \(Q\) divide \(Q-1\). Moreover \(\operatorname{ord}_{3^4}(10)=9\nmid Q-1\). Therefore \(e\mid3Q\).

There is a separate necessary consequence for any \(d\) with this largest joint prime. If \(Q\mid e\), then \(Q\mid d\). Indeed the output period is then divisible by \(Q-1\), whose two-adic order is three. Every smaller prime in the table has \(v_2(\operatorname{ord}_p(10))\le1\). Lifting its order to its prime powers introduces only powers of that odd prime. An input supported solely on these smaller primes therefore could not have a period divisible by \(Q-1\).

## Short direct proof for \(d=Q\)

The unit \(10^{(Q-1)/2}\) modulo \(Q^2\) has order two as the full order is \(Q-1\). The only nonidentity square root of one in the odd prime-power modulus \(Q^2\) is \(-1\). Thus shifting a nonterminating input cyclic tail by \(H=(Q-1)/2\) takes its fractional value \(x\) to \(1-x\). The second half of the digit cycle is the nine's complement of the first half. Its cyclic adjacent differences therefore have period dividing \(H\), which excludes \(Q\mid e\).

Now \(e\mid3\), so the cyclic difference word has period one. If its constant digit is \(\delta\), successive input digits differ by \(\pm\delta\). The parity of an input digit is unchanged after the even number \(H\) of steps, whereas the nine's complement has opposite parity. This contradicts the half-period relation and rules out all reduced numerators for \(d=Q\) at this joint prime cap.

## Direct orbit test

As a separate exact check, reduce powers of ten modulo \(Q^2\). Since their order modulo \(Q^2\) and modulo \(Q\) is \(Q-1\), each orbit of units modulo \(Q^2\) contains exactly one element congruent to one modulo \(Q\). Thus \(1+jQ\), \(0\le j<Q\), give all \(Q\) orbits. All meet the allowed square coset \(5a^2\): ten is a quadratic nonresidue modulo \(Q\) by its full order, and a unit square modulo \(Q\) lifts to a square modulo \(Q^2\). Indeed, for any square root \(x\) modulo \(Q\), solve linearly for \(t\) in \((x+tQ)^2\) modulo \(Q^2\) since \(2x\) is invertible. The property of the cyclic denominator is invariant under rotation, so the selected representative need not itself be admissible.

The cyclic difference fraction, if admissible, must be \(v/N\), with \(N=9Q^2=28{,}830{,}321{,}310{,}013{,}721\). Obtain its first eighteen difference digits as an integer \(C\) with left zero padding. The required integer \(v\) lies in
\[
     CN\le10^{18}v<(C+1)N.
\]
There is at most one since \(N<10^{18}\). The alternate all-nines expansion of one would require the entire input to alternate zero and nine, contrary to its period \(Q-1>2\). In the recorded computation no eighteen-digit prefix was all nines. If the interval contains a candidate, perform exact long division on the remaining input and candidate-output digits until the first disagreement or the whole \(Q-1\) digits match. Both original periodic words have periods dividing \(Q-1\). The product \(CN\) and its endpoint variants fit in unsigned 128-bit arithmetic, and all tenfold remainders fit in unsigned 64-bit arithmetic.

The direct test covered all 56,598,313 orbits. It found 1,630,782 candidates at eighteen digits. None matched more than 24 digits or passed the full criterion. The short proof above reaches the same conclusion without this computation. [Orbit code](exceptional_prime_orbits.cpp) · [Receipt](exceptional-q-orbits.json)
