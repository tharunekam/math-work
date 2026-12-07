# An all-period cardinality obstruction for Erdős 203

A finite covering of the exponent pairs by one divisibility fibre per prime requires **at least 145 distinct primes greater than 3**. This permits arbitrary oblique affine fibres, primes of arbitrary size and arbitrarily large periods. Even after allowing every applicable odd-power and Sophie Germain factorization for a fixed power \(D>0\), the corresponding minimum is **at least 46**.

These necessary conditions apply to finite coverings. The existence of an integer \(m\) for the original problem remains open. An uncovered exponent pair only establishes coprimality with the finite proposed set.

## Complete low-index census

For \(p>3\) write \(e_p=|\langle 2,3\rangle\bmod p|\). Taking logs to a generator gives a surjective character \(L_p(k,l)=a_pk+b_pl\bmod e_p\). A fixed \(m\) yields either no fibre or one class \(L_p=t_p\). Allow all phases independently. Positive exponent pairs represent every class of any common period, so the exceptional behavior of 2 or 3 on the axes cannot help a finite cover.

For each \(1\le e\le4000\) compute \(G_e=\gcd(2^e-1,3^e-1)\). A prime \(p\) divides this integer exactly when \(e_p\mid e\). Remove the complete prime support of every \(G_{e/r}\) for prime divisors \(r\mid e\) by repeated gcd and division. Every remaining prime has \(e_p=e\) and is \(1\bmod e\). Trial division in that progression, verifying primality of each output, determines all the primes of index exactly \(e\). Search for a generator \(2\cdot3^i\), explicitly checking its order and both logarithms. The audit finds 829 primes, up to 11,321,831. High-index primes are handled uniformly below.

## Conditional capacities

Take the six primes \(5,7,11,13,17,19\). Assign phases arbitrarily, including a dummy phase for any absent prime, and restrict attention to points avoiding all six fibres. An integer translation adjusts the next phase by any value in the image of the common kernel of the previous characters. If the next image consists of the multiples of \(d\bmod e\), it suffices to test the phases \(0,\ldots,d-1\). This gives \(1,1,2,2,4,6\) choices and exactly 96 normalized phase lists.

The common kernel has basis \((h,0),(v,w)\). It starts at \((h,v,w)=(1,0,1)\). Upon intersecting the kernel of \(ak+bl\bmod e\), set \(A=ah,B=av+bw,s=\gcd(A,e),d=\gcd(B,s)\). In the old basis the new kernel has basis \((X,0),(z,Y)\), where \(X=e/s,Y=s/d\) and \(z(A/s)\equiv -BY/s\bmod X\). This supplies both the displayed phase count and the new triangular basis. The final basis is \((360,0),(228,24)\); the 8,640 pairs \(0\le k<360,\ 0\le l<24\) represent its cosets. Write \(I=8640\) and \(C\) for the number surviving the core phases.

Independently exclude one fibre at each selected prime with prime image order \(q\) coprime to all six orders. Choose only one conditioning prime per \(q\), including when two distinct primes have that same image order. These factors and the core have coprime moduli. The surviving density is \((C/I)P\), where \(P=\prod_q(1-1/q)\). Call the resulting set \(U\). A point in \(U\) requires coverage by other primes in a pure cover.

For an unconditioned character \((a,b,e)\), let \(d=\gcd(ah,av+bw,e)\). Among the \(C\) core survivors, let \(B\) be the largest bin count of \(ak+bl\bmod d\). As the core-lattice parameters vary, the character is uniform on one class modulo \(d\). Its conditional probability on \(U\), for any phase, is at most
\[
 \frac{dB}{eC}\prod_q \frac{q}{q-1}.
\]
The product here includes only the conditioning orders \(q\mid e\) for which \((a,b)\) and the conditioning direction are parallel modulo \(q\). A transverse direction remains uniform, as does any direction with \(q\nmid e\). A parallel direction can avoid the discarded line, increasing the conditional probability by at most \(q/(q-1)\). These statements follow by counting in \(\mathbf F_q^2\) and applying CRT to distinct prime components. Every unlisted prime has \(e\ge4001\), so its conditional probability is at most \(u=I/(4001CP)\). The computation rounds every upper bound upwards to units of \(10^{-9}\).

## The power-assisted target

Assume the registered factorization conditions are available at exponent \(D\). A sufficient set requiring prime fibres consists of the points outside the class \((2,0)\bmod4\) and outside \((0,0)\bmod q\) for every odd prime \(q\mid D\). We conservatively discard the modulo-four point even if \(4\nmid D\).

For moduli \(3,4,5\) the three forbidden points are the reductions of \((30,0)\). After the phase normalization this point may be translated. Compute the distribution modulo 60 under the core restriction, including the full image of the kernel inside each sampled cell. Maximize the probability of the union of the three forbidden point classes over all \(60^2\) translations. Inclusion–exclusion uses the point counts modulo \(3,4,5,12,15,20,60\).

For every odd prime \(q\ge7\) the two-coordinate origin has conditional probability \(1/q^2\) if \(q\) is outside the conditioning indices, and at most \(1/(q(q-1))\) otherwise. Those components are independent of the core modulo 60. Bound the union by summing over primes through 101. For larger \(q=2j+1\), summing over all integers \(j\ge51\) gives the additional upper bound \(1/200\), by \(1/(2j(2j+1))<1/(4j(j-1))\). Multiplication of the core survivor fraction by this outer survivor lower bound gives the target on \(U\), rounded down. The calculation applies to each finite set of prime divisors of \(D\).

## Cardinality constraints and the universal tail

Pass to an inclusion-minimal subcover of the required exponent pairs. If a selected prime has \(q^a\mid e_p\), at least \(q\) selected indices must be divisible by \(q^a\). To see this, choose a private point for that prime. Vary both coordinates by independent multiples of \(M q^{a-1}\), with \(M\) the common prime-to-\(q\) part of all periods (including the permitted algebraic cells). All rows with smaller \(q\)-valuation keep their truth values and are false. Each row of valuation at least \(a\) projects to at most one line of the varying \(\mathbf F_q^2\), since at least one character coefficient is a unit modulo \(q\). Fewer than \(q\) lines miss a point. For a hybrid cover we use this argument only for odd \(q\). If \(a=1\) and \(q\mid D\), avoid the single extra algebraic point as well: \(q-1\) lines and a point occupy at most \(q(q-1)+1<q^2\) points. For \(a>1\) the private point's residues modulo \(q\) stay fixed. The other algebraic conditions stay fixed by the choice of \(M\). Large positive representatives of the constructed congruences are available.

Given a proposed cardinality \(n\), retain the explicit rows of weight above \(u\). All other rows, including conditioning primes of weight zero, may be replaced in the upper bound by unlimited placeholders of weight \(u\) with arbitrary index divisibility. For each prime power \(q^a\) in a retained row, find the highest \(q\) eligible weights (padding with placeholders) and add the largest \(n-q\) remaining weights. If this is below the target, all rows with \(q^a\mid e\) can be discarded. The case \(q>n\) is immediate. Repeat as long as more rows can be discarded. Whenever the top \(n\) remaining weights sum to less than the target, no such cover exists for those phases. Conditioned-away primes count toward the total \(n\) and can be conservatively assigned placeholder weight in this test.

## Replay

Run the following command with Node.js 18 or later.

~~~sh
node affine_barrier.mjs
~~~

Compare the complete output with [receipt.json](receipt.json). On all 96 phase lists the code excludes \(n=144\) for pure covers and \(n=45\) for hybrid covers. An independent sieve checks the low-index census for every prime from 5 through 200,000 using multiplicative orders instead of cyclotomic gcds. A second check enumerates all 435,600 points of a \(660\)-period square using raw residues \(2^k3^l\bmod p\) and matches the conditional maxima for primes 61 and 67.

Prior work on bounded-period pure covers, and earlier low-index census and common-shear tests, is available in the [October period obstruction](https://www.erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools) and the [August cover-theory report](https://github.com/edisonymy/erdos-lean-research/blob/main/research/full_solution_scout/erdos203_cover_theory_max_2026-08-03/REPORT.md).
