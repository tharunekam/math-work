# Counting maximal squarefree moduli with 24 prime factors

Let $j(n)$ be the maximum spacing of successive reduced residues modulo $n$, including the cyclic seam. Let $S$ consist of all primes through 61 together with 73, 89 and 101. Its product is $D=76964283982898776138308824190$. Hajdu and Saradha proved that the largest spacing over all moduli with 24 distinct prime factors equals 236, that the corresponding primorial spacing equals 234, and that all 21 members of $S$ divide every maximizer. The half-interval classes in the positive witness below come from their proof of Theorem 1.2. The prime support restriction comes from their Theorem 1.3 and Table 1. [Hajdu and Saradha, *Disproof of a conjecture of Jacobsthal*, Mathematics of Computation 81 (2012), 2461–2471](https://math.unideb.hu/sites/default/files/inline-files/jacobsrevsaradha.pdf)

**Theorem.** For distinct primes $p,r>116$ and a prime $q\notin S\cup\{p,r\}$, one has $j(Dpqr)=236$ if and only if $q=79$. Consequently
$$
\#\{n\le X:n\text{ squarefree},\ \omega(n)=24,\ j(n)=236\}
\sim\frac{X\log\log X}{6080178434649003314926397111010\log X}.
$$
When labels are restricted to primes at most $z$, the number of maximizing 24-element supports equals $\binom{\pi(z)-30}{2}+O(\pi(z))$ for $z\ge127$. There are 30 primes through 116.

## The finite test

A spacing of 236 gives an interval of 235 covered integers. The chosen class modulo two leaves at least 117 sites of the opposite parity. Select a run of 117 of those sites and index it from 1 through 117. Each odd prime gives one class on the indices. Conversely, any covering of the indices gives a covering of 235 consecutive integers. Use the odd class modulo two and double each half-residue for its odd prime. The Chinese remainder theorem translates the prescribed classes to a common interval of integers with a divisor from the support at every site. Each prime above 116 can hit any chosen index and can hit at most one. It is therefore valid to represent each such prime by a distinct proxy prime greater than 116.

When all three supplementary primes exceed 116, the mandatory-core certificate rules out every assignment. Otherwise the choices outside $S$ at most 116 are $67,71,79,83,97,103,107,109,113$. Our finite certificate tests each choice together with two singleton proxies. Across the eight negative cases and the three-singleton case, 11,455 leaves have strict integer inequalities. Each initial case fixes the three small residues modulo 3, 5 and 7. An internal node tests one prime and one residue. Its true branch removes the prime and its covered sites. Its false branch removes only the tested residue from that prime’s available choices. At each leaf the total weight of the remaining sites exceeds the sum, over primes, of the largest weight any allowed class can cover. Every assignment is represented by one branch.

Keeping the 22 original rows for $S\cup\{79\}$ leaves just $0,116,120,236$ in the closed interval $[0,236]$. Two supplementary primes cover 116 and 120. In fact this works for any two distinct primes outside $S\cup\{79\}$. Every prime divisor of 116 and 120 belongs to $S$, so the endpoint units survive with either assignment. The upper bound needed to conclude equality is the published rank-24 theorem.

## Counting

Every maximal support contains $S$. When exactly two primes exceed 116, the theorem gives precisely the supports $S\cup\{79,p,r\}$. The three-singleton certificate excludes three primes exceeding 116. Each further maximizing support has at least two of its three supplementary primes selected from a fixed finite set. Consequently, those remaining supports contribute $O(X/\log X)$ moduli at most $X$. The main family consists of $79D$ times products of two distinct primes greater than 116. Landau’s semiprime asymptotic gives the formula. Excluding a fixed finite set of prime factors costs $O(X/\log X)$, and the square cases contribute $O(\sqrt X)$. Counting unordered pairs of prime labels gives the stated formula for a prime cutoff.

The actual published example uses all primes through 89 except 71 and adds 101. Its full modulus is $33811872275083107434305694334326610$. The CRT left endpoint in this certificate is $33669069844017130612219736723151917$. The adjacent Lean source encodes this interval against the registered Erdos970.IsJacobsthalBound. The integer certificates and any native Lean verdict have separate receipts.

## Reproduction

Run **python3 verify.py** in this directory. The standard-library checker reconstructs all 105 initial cases for every tree, visits both children of each branch and verifies each integral inequality. It also checks all 237 positions of the published sample by gcd. The single-prime case index records the tree hashes, margins and sizes.
