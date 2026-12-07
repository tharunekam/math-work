# Congruences for the remaining prime powers

Let $u$ be an odd core and let $s=\sigma(u)$. Write the remaining factor as $y$, a product of $r$ distinct odd prime powers with bases at least $P$ and coprime to $u$. An uncovered excess $x$ must satisfy $s\,\sigma(y)=2uy+x$ and $uy<B$.

The prime bases are bounded below, in order, by $P,P+2,\ldots,P+2(r-1)$. If the product of these lower bounds with $uP^{t+1}$ is at least $B$, then at most $t$ exponents can exceed one. Hence at least $r-t$ factors have an even divisor sum. It follows that $s2^{r-t}$ divides $2uy+x$. This linear congruence places $y$ in an arithmetic progression. The verifier tests its least terms above or equal to the product of the $r$ odd lower bounds. Each actual term is odd and coprime to $u$, and no prime below $P$ divides it.

The executable tabulates $(y,\sigma(y))$ modulo 32. For an odd base residue $q$, exponent one gives $(q,1+q)$. Exponents 2 through 33 cover all higher exponents. Indeed, $q^{32}=1\bmod32$, and $1+q+\cdots+q^{31}=\prod_{j=0}^4(1+q^{2^j})$ has five even factors. Multiplying $r$ such pairs and retaining the minimum count of exponents above one for each residue pair covers every allowable tail. Both residues change periodically along the progression, since the step in $(2uy+x)/s$ is an integer. Finally, if $y=2\bmod3$, pairing each divisor $d$ with $y/d$ pairs residues 1 and 2 modulo 3, with no fixed point. Thus $3\mid\sigma(y)$.

The usable exclusions are exact. When the finite progression search cannot justify a conclusion it leaves the branch open for the ordinary recursion. The full valuation-one census then has 777,920 visited nodes instead of 1,864,711. This supplementary executable uses stronger necessary conditions; the prepared Lean candidate uses @brandontomlin2's original kernel search unchanged.

The same independent residue search also closes all 92 ten-prime rows with exponents 1 through 23, in 1,855,687 nodes and 292,343 final-prime tests. The original generic computation closed the same rows in 5,250,178 nodes and 739,789 final-prime tests. The simple consecutive-odd lower product excludes every exponent at least 24.
