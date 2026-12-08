# Opposite divisors from many factors

Fix a modulus m>0. A factor q is usable when q has a power equal to -1 modulo m. Let S(n) be the set of residues of positive divisors of n modulo m. Multiplying n by q preserves S(n) and adds q*S(n). If it does not increase the cardinality, S(n) is stable under q. Since 1 belongs to S(n), this already supplies a divisor equal to -1 modulo m. While no pair of opposite divisors exists, every usable factor strictly increases the cardinality, and disjointness of S(n) and -S(n) bounds twice its cardinality by m. Thus any product of L usable factors dividing x, where m<2(L+1), forces a,b dividing x with m dividing a+b. Repetitions are allowed. For an odd prime m the threshold (m-1)/2 is attained by repeated primitive roots. For p+m=5x and m<=2p this supplies the exact first alternative of the registered R2.H2 conclusion.

The finite state replay enumerates all unabsorbed residue sets for offsets 19 and 29. It includes every sequence of factors, without listing equivalent permutations separately. For modulus 29 the result covers 21 of 28 units, including squares of even order. The general result does not assume primality of the modulus or of p.

Run: node --input-type=module -e "import('./census.mjs').then(m=>console.log(JSON.stringify(m.main(), null, 2)))".
