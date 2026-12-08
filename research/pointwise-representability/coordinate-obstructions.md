# Restrictions on both coordinates in Sun’s four-square problem

Write a Sun representation as
\[
 n=r^2+s^2+x^2+y^2,\qquad r=2^a3^b,\quad s=2^c5^d
\]
with all exponents and coordinates nonnegative integers. For \(n\equiv7\pmod8\), the possible pairs \((a,c)\) are \((0,0),(1,0),(0,1)\). Indeed, square residues modulo 8 are 0, 1, 4. If either restricted square is 0, subtracting both restricted squares leaves 3, 6, or 7 modulo 8, impossible for two squares. The same applies if both restricted squares are 4.

For a prime \(q\equiv3\pmod4\), a positive sum of two squares has even \(q\)-adic valuation. Otherwise a common factor can first be divided out of both coordinates and the resulting congruence would make \(-1\) a square in the residue field. Throughout, an exact odd valuation also rules out a zero residual.

## Infinitely many inputs with least first restricted root exactly 3

The two prime chains and the propagation by exact odd valuations are from the earlier W105 argument in [whole-branch.md](https://github.com/tharunekam/math-work/blob/a7662dc11abc4001b38b6f33cafca9fed7d67d7b/research/primitive-selector/whole-branch.md). The new step couples the \((r,c)=(1,1),(2,0)\) channels through their common offset at \(d=0\). A separate prime eliminates that common offset. This permits three channels to use two chains.

There exist infinitely many \(n\equiv7\pmod8\) with a primitive representation having \(r=3,s=1\), such that every representation has \(3\mid r\). In particular the least first restricted root is exactly 3.

Start chains A and B from \(3\to31\) and \(3\to7\), respectively. Each edge \(p\to q\) has \(q\equiv3\pmod4\), \(\operatorname{ord}_q(25)=p\), and odd \(s_q=v_q(25^p-1)\). For the initial edges use \(25^3-1=2^3 3^2\cdot7\cdot31\). To continue, choose an odd-valuation prime \(q\equiv3\pmod4\) of \((5^p-1)/4=1+5+\cdots+5^{p-1}\equiv3\pmod4\). Its order on 5 is \(p\), hence also on 25. Its valuation in \(25^p-1\) equals the valuation just chosen, because \(q\nmid5^p+1\). Moreover \(q\ge2p+1\) and \(q^{s_q+1}\le5^{2p}\), also valid on the initial edges. The two chains after 3 are disjoint because every vertex has a unique parent determined by its order. Neither chain contains 11, whose order on 25 is 5.

For a large positive integer \(E\), truncate each chain as soon as the product \(L\) of its vertices first exceeds \(E+1\). Prescribe the following congruences.
\[
\begin{aligned}
 n&\equiv7\pmod8,& n&\equiv5\pmod9,& n&\equiv16\pmod{121},\\
 n&\equiv1+25^{-1}\pmod{q^{s_q+1}} &&(q\in A,\ q\ne3),\\
 n&\equiv5\pmod{q^{s_q+1}} &&(q\in B,\ q\ne3).
\end{aligned}
\]

Suppose \(r=1,c=0\). The period of 25 modulo 9 is the sequence \(1,7,4\). Unless \(d\equiv-1\pmod3\), the residual \(n-1-25^d\) has valuation 1 at 3. If an edge of A has \(p\mid d+1\) but \(q\nmid(d+1)/p\), the geometric-series identity gives \(v_q(25^{d+1}-1)=s_q\). Multiplying the residual by the unit 25 gives the same valuation by the prescribed congruence. Consequently every vertex of A divides \(d+1\). Their product exceeds \(E+1\), so \(d>E\).

Suppose \((r,c)=(1,1)\) or \((2,0)\). Both offsets at \(d=0\) are 5, and \(v_{11}(n-5)=1\). For \(d>0\), the mod-9 test in both channels forces \(3\mid d\), since the offset modulo 9 must equal 5 to avoid valuation 1 at 3. At every edge of B the residual is congruent modulo \(q^{s_q+1}\) to \(4(1-25^d)\) or \(1-25^d\), respectively. The same geometric-series argument now forces every vertex of B to divide \(d\). It follows that \(d>E\).

Realize the congruences by writing \(n=10+x^2+y^2\). Modulo 8 take \((x,y)=(1,2)\), and modulo 9 take \((2,0)\). Modulo 11 the target \(n-10\) is 6. At every A prime the target is \(-224/25\), nonzero since A omits 7. At every B prime it is \(-5\), nonzero. For every odd prime any nonzero residue is a sum of two squares: the squares and the translates of negative squares each have cardinality \((q+1)/2\), so they intersect. A unit coordinate lifts the sum to any specified higher prime power by changing it by \(j q^h\) and selecting the next digit using the invertible derivative. CRT now gives two independent coordinate classes modulo the product \(M\) of all prescribed moduli.

For completeness, \(\log M=o(E)\). If \(P\) is the penultimate prime in either truncated chain, the product through \(P\) is at most \(E+1\). The product preceding \(P\) tends to infinity as \(E\) tends to infinity, so \(P=o(E)\). The sum over predecessors in that chain is less than \(2P\), since each vertex more than doubles its predecessor. By the prime-power bound the log contribution of this chain is less than \(4P\log5\). The remaining moduli have constant product. For all sufficiently large \(E\), therefore, \(M<3^E\). Choose \(3^E\le x<3^E+M\) and \(0\le y<M\) in the CRT classes. Then \(9^E\le n<10+5\cdot9^E<25^E\). An admissible \(d\) must satisfy \(25^d\le n\), hence \(d<E\), contradicting all three forbidden channels. The constructed representation uses \((r,s)=(3,1)\). Its coordinate 1 ensures primitiveness. The lower bound on \(n\) gives infinitely many distinct inputs.

## Infinitely many inputs with least second restricted root exactly 125

There exist infinitely many \(n\equiv7\pmod8\) for which every representation uses \(5^3\mid s\), and a primitive representation with \(r=1,s=125\).

Require \(n\equiv31\pmod{81}\). For \(s=1,2,5,10,25,50\), the exact 3-adic valuations of \(n-s^2\) are respectively \(1,3,1,1,3,1\). These follow by evaluating \(31-s^2\) modulo 81. For \(b\ge2\), the first restricted square is divisible by 81. Subtraction preserves the displayed odd valuation, so none of the six second roots is possible. For \(b\le1\), the mod-8 condition restricts the first root to \(1,2,3,6\). Let \(F=\{r^2+s^2:r\in\{1,2,3,6\},\ s\in\{1,2,5,10,25,50\}\}\). For each distinct \(f\in F\), choose a distinct prime \(q_f\equiv3\pmod4\) greater than \(T=1+125^2\). Such primes abound by Euclid's argument applied to four times a finite prime product minus one. Prescribe \(n\equiv f+q_f\pmod{q_f^2}\). Then \(v_{q_f}(n-f)=1\), excluding every remaining pair.

Write \(n=T+x^2+y^2\). Since \(f<T<q_f\), the required residue of \(n-T\) is nonzero at every \(q_f\). Its residue modulo 3 is 2, which has unit-coordinate solutions, for example \(1^2+1^2\); lift these to 81. Modulo 8, \(T\equiv2\) and one can again take \((x,y)=(1,2)\). Apply prime-power lifting and CRT as above. Varying \(x\) in its class supplies unbounded primitive inputs. When \(n\equiv7\pmod8\), every second root with \(d<3\) is in the six-element list. Thus \(125\mid s\) in every representation, with equality realized by construction.

## Individual inputs with restrictions on both roots

The following input imposes both bounds on the same integer. For \(n=9,990,895\), every representation has \(r\ge18\) and \(s\ge250\). Its complete list of restricted pairs and one witness for each is

| First root | Second root | First free root | Second free root |
| ---: | ---: | ---: | ---: |
| 18 | 3125 | 189 | 435 |
| 27 | 3125 | 246 | 405 |
| 81 | 250 | 135 | 3147 |
| 162 | 3125 | 99 | 435 |

A smaller instance \(n=4,652,023\) has just two pairs: \((3,25,645,2058)\) and \((81,250,459,2091)\), listed as \((r,s,x,y)\). An independent Python enumeration considers every compatible exponent and tests the binary residual by an integer square-root scan. The finite claims are computational results pending kernel certification.
