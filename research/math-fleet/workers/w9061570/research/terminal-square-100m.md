# Complete terminal-square search through a cofactor of 100 million

Let (F) be the product preceding the greatest prime (q), and let (C) be the exact prime-and-exponent decimal encoding of (F). If (q) occurs exactly twice, with (L) digits, a fixed point must satisfy

$$Fq^2 = 10(C 10^L+q)+2.$$

The case (q=2) has (F=1) and gives 22 on input 4. The terminal digit excludes (q=5). For every odd candidate prime, reducing the equality modulo 4 gives (4\mid F). Reducing modulo 5 gives (F\equiv2,3\pmod5), since (q^2\equiv1,4\pmod5). Thus (F\equiv8,12\pmod{20}), and exactly ten million cofactors through 100,000,000 survive these necessary conditions.

For fixed (F,C), the bounds (10C/F<q<100(C+1)/F) follow from (q<10^L\le10q) and the encoding being strictly less than (10(C+1)10^L). The greatest prime must exceed every prime in (F). The resulting closed integer intervals leave 6,852,342 cofactors and 12,966,010 decimal-width cases.

For each width the discriminant test is

$$(Fq-5)^2=25+F(10C10^L+2).$$

The first implementation factors each cofactor by an ordered segmented sieve. It screens the discriminant for quadratic residues modulo 15,015, computes its exact integer square root and checks divisibility by (F). The second implementation independently trial-factors each cofactor and searches the original quadratic by integer bisection. Both passed all 50 intervals and returned the same counts at every interval. The sole integer crossing admitted by the necessary prime conditions is (F=32,C=25,q=9), giving 2592. Its greatest factor candidate is composite.

The result excludes every original fixed point whose greatest prime occurs twice and whose preceding cofactor is at most 100,000,000. The root existence question remains open.
