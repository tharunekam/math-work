# Infinitely many primitive inputs with least second restricted root 3125

Write a Sun representation as
\[
 n=(2^a3^b)^2+(2^c5^d)^2+x^2+y^2
\]
with nonnegative integers throughout. There are arbitrarily large \(n\equiv7\pmod8\) whose least possible second restricted root is exactly \(3125=5^5\). Each has a representation with first root 1, so this representation is primitive.

The construction uses the prime-chain forcing method from [the earlier W105 proof](https://github.com/tharunekam/math-work/blob/a7662dc11abc4001b38b6f33cafca9fed7d67d7b/research/primitive-selector/whole-branch.md). Here the variable exponent is that of 3 in the first root. A covering system with period 4725 exhausts that exponent, and one free digit at each prime guarantees the represented witness survives. The source primes were found using [the Cunningham factor tables](https://homes.cerias.purdue.edu/~ssw/cun/index.html). The numerical conditions below are verified from the accompanying integer certificates.

## The finite exceptional channel

Put \(T=1+3125^2=9765626\). Impose \(n\equiv7\pmod8\) and \(n\equiv31\pmod{81}\). Square residues modulo 8 are 0, 1, 4. Thus \(a,c\le1\) and at most one of \(a,c\) equals 1. For if one restricted square is 0, or if both are 4, then the residual is 3, 6 or 7 modulo 8. None is a sum of two square residues.

An inert prime here means a prime congruent to 3 modulo 4. If an inert prime divides a sum of two squares, it divides both coordinates since \(-1\) is a nonsquare modulo the prime. Every nonzero sum of two squares therefore has even valuation at that prime.

The possible second roots below 3125 are
\[
1,2,5,10,25,50,125,250,625,1250.
\]
For the nine roots other than 250, in the displayed order, the valuations \(v_3(n-s^2)\) are \(1,3,1,1,3,1,1,1,1\). These follow by reducing \(31-s^2\) modulo 81. If \(b\ge2\), subtracting the first square preserves that odd valuation. For \(b\le1\) there are only four possibilities \(r\in\{1,2,3,6\}\) for the first root. To every distinct offset \(f=r^2+s^2\) assign the prime \(l_f\) in the [finite blocker list](small-offset-blockers-3125.json) and impose \(n\equiv f+l_f\pmod{l_f^2}\). The 35 assigned primes are distinct, satisfy \(l_f\equiv11\pmod{12}\), divide neither \(T-f\) nor the fixed moduli 8 and 81, and are outside the source list below. The residual has valuation exactly 1, ruling out all these pairs.

It remains to exclude \(s=250=2\cdot5^3\). Here \(a=0\), so the required residual would be \(n-62500-9^b\).

## The covering certificate and successor primes

The [44 source rows](covering-seeds-3125.json) give triples \((m,a_0,q_0)\) with \(q_0\) distinct inert primes, \(0\le a_0<m\), and \(m=\operatorname{ord}_{q_0}(9)\). Each \(m\) divides \(4725=3^3 5^2 7\); none equals 7. For each of the 4725 residues \(b\) at least one row satisfies \(b\equiv a_0\pmod m\). At each source \(62500+9^{a_0}-T\not\equiv0\pmod{q_0}\). All sources other than 11 have \(v_{q_0}(9^m-1)=1\). In the row \(q_0=11,m=5\) we have \(9^5\equiv1\pmod{121}\). Prescribe
\[
 n\equiv62500+9^{a_0}+11\pmod{121}.
\]
This kills its entire class, since all its candidate residuals would have valuation 1.

Start a chain at each of the remaining 43 sources. From any vertex \(p\) choose an inert prime \(q\) whose valuation in \((3^p+1)/4\) is odd. The quotient is 3 modulo 4 because \(p\equiv3\pmod4\) and \(3^p\equiv11\pmod{16}\). The order of 3 modulo \(q\) is \(2p\), since \(3^p\equiv-1\), while order 2 would force \(q\mid4\). Hence \(\operatorname{ord}_q(9)=p\) and \(q\ge2p+1\). The exact valuation \(h=v_q(9^p-1)\) is odd: \(q\) divides \(3^p+1\) but not \(3^p-1\). Furthermore \(q^{h+1}\le3^{2p}\), since \(q^h\le(3^p+1)/4<3^p\).

The chains are disjoint. Each nonsource has unique predecessor \(\operatorname{ord}_q(9)\). No source can be a nonsource: its order would have to be a prime vertex dividing 4725, but the source orders never equal 7 and no vertex is 3 or 5. If two chains met after their sources, tracing predecessors would force a shared source. The finite blockers cannot appear among the successors. At each \(l_f\) the finite certificate also verifies \(3^{(l_f-1)/2}\equiv1\pmod{l_f}\). Since \((l_f-1)/2\) is odd, no power of 3 modulo \(l_f\) can equal \(-1\).

## A moving exponent residue

Fix a large integer \(E\). In a row with source other than 11, start at the source with \(B=m\) and \(A=a_0\). The following invariant holds at the current vertex \(q\), with \(v=\operatorname{ord}_q(9)\) and \(h=v_q(9^v-1)\).

1. Every exponent from this row still capable of giving a representation satisfies \(b\equiv A\pmod B\), where \(0\le A<B\).
2. We have \(v\mid B\), \(q\nmid B\), and \(62500+9^A-T\not\equiv0\pmod q\).

At the source this is precisely the finite certificate and \(m\mid q_0-1\). For a step choose the successor \(q'\) just described and let \(H=A+tB\), where \(\lceil q/2\rceil\le t<q\). Choose \(t\) so that
\[
62500+9^H-T\not\equiv0\pmod{q'}.
\]
Since \(\operatorname{ord}_{q'}(9)=q\) and \(q\nmid B\), the powers \(9^{A+tB}\) are distinct as \(t\) varies modulo \(q\). At most one digit is forbidden. All sources are at least 7, so the upper half contains at least two digits.

Prescribe \(n\equiv62500+9^H\pmod{q^{h+1}}\). Its difference from \(T\) is a unit at \(q\) by the second invariant and \(v\mid H-A\). If \(b\equiv A\pmod B\) but \(q\nmid b-H\), then \(b\ne H\) and \(v\mid |b-H|\). Factoring \(9^{|b-H|}-1\) as \((9^v-1)\) times a geometric sum gives valuation exactly \(h\) at \(q\): the second factor is \(|b-H|/v\not\equiv0\pmod q\). Thus \(n-62500-9^b\) also has exact odd valuation \(h\), even if \(b<H\). Consequently an admissible exponent must have \(q\mid b-H\), hence \(b\equiv H\pmod{Bq}\).

Update \(A\) to \(H\), \(B\) to \(Bq\), and \(q\) to \(q'\). The new modulus is \(m\) times the product through the previous vertex, and its successor exceeds every previous factor, including \(m\). Thus the second invariant holds, by construction of the digit and \(q'\). The first holds with
\[
 Bq/2\ \le H < Bq
\]
in the old notation. Stop the first time the updated modulus exceeds \(2E\). Its least admissible residue is then greater than \(E\). Every nonnegative admissible exponent is at least that residue.

## Simultaneous realization and the size bound

Let \(M\) be the product of all the prescribed moduli. The associated primes are disjoint, with 8 and 81 also coprime to them. We claim \(\log M=o(E)\). Fix in advance one infinite chain for each source, for example by always choosing its least eligible successor. In a chain let \(P\) be the penultimate vertex used. The modulus \(m\) times the chain product through \(P\) is at most \(2E\); its product of factors before \(P\) tends to infinity with \(E\). Thus \(P=o(E)\). The predecessors of the nonsource vertices sum to less than \(2P\) because successive vertices more than double. The bound \(q^{h+1}\le3^{2p}\) makes the sum of the logarithms of the nonsource moduli less than \(4P\log3\). Source moduli and finite blocker moduli contribute only a constant. There are 43 chains, proving the claim.

Write \(n=T+x^2+y^2\). Modulo 8 the desired square sum is 5, attained by 1 and 2. Modulo 3 its residue is 2, attained by 1 and 1. Modulo every other chosen prime the desired residue is nonzero by the finite tests or the chain invariant. Every nonzero residue modulo an odd prime is a sum of two squares: the squares and the residue minus a square are two sets of cardinality \((p+1)/2\) in a field with \(p\) elements. At least one coordinate is a unit. Adjusting that coordinate by a multiple of \(p^i\) lifts the sum to any prescribed next digit modulo \(p^{i+1}\). This applies at 3 through 81 as well. CRT provides separate residue classes for \(x\) and \(y\) modulo \(M\).

For all sufficiently large \(E\), \(M<2^E\). Choose representatives with \(2^E\le x<2^E+M\) and \(0\le y<M\). We obtain
\[
 4^E\le n<T+5\cdot4^E<9^E.
\]
Every feasible first exponent therefore satisfies \(b<E\). Each row of the covering excludes its candidate exponents, so the second root 250 is impossible. The other smaller second roots were already excluded, and the constructed representation attains 3125. Unboundedness follows from \(n\ge4^E\).
