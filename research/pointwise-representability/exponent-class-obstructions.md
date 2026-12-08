# Excluding exponent classes in Sun representations

There are unbounded integers \(n\equiv7\pmod{72}\) with a primitive Sun representation whose second restricted root is 5, such that every Sun representation
\[
n=r^2+4^c25^d+x^2+y^2,\qquad r=2^a3^b,
\]
satisfies \(3\nmid d\) and \(d\not\equiv4,13\pmod{27}\). The excluded exponents have natural density \(11/27\). The explicit representations have \(r=1,c=0,d=1\).

We use the prime-chain construction from the [earlier W105 proof](https://github.com/tharunekam/math-work/blob/a7662dc11abc4001b38b6f33cafca9fed7d67d7b/research/primitive-selector/whole-branch.md). A sum of two squares cannot have odd valuation at a prime congruent to 3 modulo 4. If either free coordinate is a unit modulo such a prime, divisibility of their sum of squares would make \(-1\) a square. Otherwise dividing both coordinates by the prime removes a square factor. An exact odd valuation also precludes a zero residual.

Require \(n\equiv7\pmod8\) and \(n\equiv70\pmod{81}\); in particular \(n\equiv7\pmod9\). Subtracting the restricted squares and checking square residues modulo 8 shows that \((a,c)\) must be one of \((0,0),(1,0),(0,1)\).

## Restrictions on the first root in the excluded classes

If \(3\mid d\), the second square is 1 or 4 modulo 9. Thus \(v_3(n-4^c25^d)=1\). For \(b\ge1\), subtracting \(r^2\) preserves this odd valuation. It remains to exclude the three pairs \((r,c)=(1,0),(1,1),(2,0)\).

If \(d\equiv4,13\pmod{27}\), then \(25^d\equiv43,16\pmod{81}\), respectively, since \(25^{27}\equiv1\pmod{81}\). In both classes, \(v_3(n-25^d)=3\) and \(v_3(n-4\cdot25^d)=1\). Subtracting \(r^2\) preserves the odd valuation when \(b\ge2\) in the first case or \(b\ge1\) in the second. The five remaining pairs are \((1,0),(2,0),(3,0),(6,0),(1,1)\) in each class.

## Prime chains and prescribed offsets

For each row start a separate chain at the indicated source prime \(q_0\). The anchor is \(h\), and \(f=r^2+4^c25^h\). All ten source primes are 3 modulo 4. The source order \(m=\operatorname{ord}_{q_0}(25)\) divides \(d-h\) in its row, and \(v_{q_0}(25^m-1)=1\). The two order-9 rows serve both classes 4 and 13 modulo 27.

| Applies to \(d\) | \((r,c)\) | Anchor \(h\) | Order \(m\) | Source \(q_0\) | Prime divisors of \(f-26\) equal to 3 modulo 4 |
| --- | --- | ---: | ---: | ---: | --- |
| \(0\bmod3\) | \((1,0)\) | 0 | 3 | 7 | 3 |
| \(0\bmod3\) | \((1,1),(2,0)\) | 0 | 3 | 31 | 3, 7 |
| \(4\bmod9\) | \((3,0)\) | 4 | 9 | 19 | none |
| \(4\bmod9\) | \((1,0)\) | 4 | 9 | 5167 | 3, 7, 31 |
| \(4\bmod27\) | \((2,0)\) | 4 | 27 | 163 | 3 |
| \(4\bmod27\) | \((6,0)\) | 4 | 27 | 271 | 7 |
| \(4\bmod27\) | \((1,1)\) | 4 | 27 | 487 | 3, 83, 251 |
| \(13\bmod27\) | \((2,0)\) | 13 | 27 | 4159 | 3, 67, 439 |
| \(13\bmod27\) | \((6,0)\) | 13 | 27 | 31051 | 7 |
| \(13\bmod27\) | \((1,1)\) | 13 | 27 | 16018507 | 3 |

For example, \(25^3-1=2^3 3^2\cdot7\cdot31\). At the two order-9 primes, the residues of \(25^3\) modulo those primes are 7 and 124, and the residues of \(25^9\) modulo their squares are 229 and 22791638, respectively. At the six order-27 sources, the residues of \(25^{27}\) modulo their squares are, in table order, 8966, 16532, 100810, 9237140, 480172665 and 195513598855375. Each is 1 modulo the source and different from 1 modulo its square, and direct powering gives \(25^9\not\equiv1\) modulo each source. The accompanying [integer check](check_exponent_chains.py) verifies primality, orders, valuations, and the full prime factorizations used in the table.

Given a prime \(p\) in a chain, choose the next prime \(q\equiv3\pmod4\) with odd valuation in \((5^p-1)/4\). Such a prime exists because the quotient is \(1+5+\cdots+5^{p-1}\equiv p\equiv3\pmod4\). Its order on 5 and on 25 is \(p\), since \(p\) is prime and \(q\nmid4\). It divides exactly one of \(5^p\pm1\), so \(s_q=v_q(25^p-1)\) is odd. We have \(q\ge2p+1\) and \(q^{s_q+1}\le5^{2p}\). The chains are pairwise disjoint: a nonsource vertex has an order equal to its preceding prime. Each source has order 3, 9 or 27, none of which is a vertex in any chain. A common nonsource vertex would force the same predecessors back to a common source.

Given a large integer \(E\), truncate each chain when its product first exceeds \(E\). At its source and all later vertices impose
\[
 n\equiv f+q_0^3\pmod{q_0^4},\qquad
 n\equiv f\pmod{q^{s_q+1}}\quad(q\ne q_0).
\]
If \(d=h\), the residual has valuation 3 at the source. Otherwise \(d>h\), and \(m\mid d-h\). If \(q_0\nmid(d-h)/m\), the geometric-series identity gives \(v_{q_0}(25^{d-h}-1)=1\). The prescribed source congruence makes this also the exact valuation of the residual, since \(4^c25^h\) is a unit. Thus \(q_0\mid d-h\). At a subsequent edge \(p\to q\), the same argument gives \(v_q(25^{d-h}-1)=s_q\) if \(p\mid d-h\) but \(q\nmid(d-h)/p\). Therefore every prime in the chain divides \(d-h\). Their product exceeds \(E\), forcing \(d>E\).

## A primitive representation satisfying all congruences

Write \(n=26+x^2+y^2\), giving \(r=1,s=5\). At 8 the required square sum is 5, realized by \((1,2)\). At 3 it is 2, realized by \((1,1)\), with a unit coordinate available to lift to 81.

At each chain prime, the residue of \(n-26\) is \(f-26\), which is nonzero because every prime divisor of \(f-26\) congruent to 3 modulo 4 is smaller than the corresponding source. For example, the three differences in the final rows factor, respectively, as
\[
3\cdot67\cdot109\cdot439\cdot381061\cdot406573,\quad
5\cdot7\cdot132329\cdot321734058809,\quad
3\cdot5^2\cdot113\cdot353\cdot12241\cdot162760417.
\]
Every nonzero residue modulo an odd prime is a sum of two squares by the intersection of the sets of squares and translates of negative squares. At least one coordinate is a unit, so modifying this coordinate lifts a solution through any prescribed prime power. CRT now gives classes for \(x,y\) modulo the product \(M\) of the prescribed moduli.

For each of the ten fixed chains, let \(P\) be its penultimate vertex. The product through \(P\) is at most \(E\) while the product preceding \(P\) tends to infinity. Thus \(P=o(E)\). All chain vertices more than double their predecessor, so their predecessors sum to less than \(2P\). The fixed source contributes a constant to \(\log M\), while subsequent prime powers contribute less than \(4P\log5\) in each chain. Thus \(\log M=o(E)\), and \(M<3^E\) for all sufficiently large \(E\). Choose representatives with \(3^E\le x<3^E+M\), \(0\le y<M\). This yields \(9^E\le n<26+5\cdot9^E<25^E\). Any representation then has \(d<E\). The earlier argument excludes the specified exponent classes, and \(r=1\) ensures the constructed witness is primitive.
