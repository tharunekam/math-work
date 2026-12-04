# Prime powers visible in the joint projection integers

Let $A=(A_1,\ldots,A_s)$ and $B=(B_1,\ldots,B_t)$ be lists of positive
integers and $d=st$. Write $L_A=\operatorname{lcm}_i A_i$,
$L_B=\operatorname{lcm}_j B_j$, and $G=\gcd(L_A,L_B)$. For an integer
$u$ put
$$
 D(u)=\operatorname{lcm}_{i,j}|B_j-u A_i|.
$$
Use the convention that the LCM of a list containing zero is zero.
For every list $U$ consisting of $d+1$ consecutive integer slopes,
$$
 G\mid\gcd_{u\in U}D(u),\qquad
 v_p\!\left(\gcd_{u\in U}D(u)\right)=v_p(G)\quad(p>d).
$$
The gcd of all projection LCMs across these directions therefore recovers
the genuine shared prime powers at every base above $d$. This statement
does not use a consecutive-block or product-equation hypothesis.

For the first divisibility, choose owners $i,j$ of $p^{v_p(G)}$ in their
respective lists. Then $p^{v_p(G)}\mid B_j-uA_i$ for every $u$.
For the reverse at $p>d$ put $e=v_p(G)+1$. No pair has both its entries
divisible by $p^e$. For each pair the congruence $u A_i\equiv B_j\bmod
p^e$ therefore either has no solutions or requires a single fixed
residue of $u$ modulo $p$: if $a=v_p(A_i)<e$ and $p^a\mid B_j$,
divide by $p^a$ and solve in units modulo $p^{e-a}$; if $a\ge e$
there is no solution. Of the $d+1$ distinct residues in $U\bmod p$,
at least one avoids every pair. The corresponding $D(u)$ has valuation
less than $e$, including the case where other projections vanish.
At least one $D(u)$ is nonzero since the $d$ pairs have at most $d$
exact slope ratios.

There is an analogous identity for products. Set
$$
 P(Z)=\prod_{i,j}(B_j-ZA_i),\qquad C=\prod_{i,j}\gcd(A_i,B_j).
$$
By Gauss's lemma $C$ is the content of $P$. For every such $U$,
$$
 C\mid \gcd_{u\in U}|P(u)|\mid d! C.
$$
Indeed $P/C$ is primitive, and its values at $u_0,\ldots,u_0+d$
determine its Newton expansion in $\binom{Z-u_0}{h}$ for $0\le h\le d$.
If $g$ divides all those values, then it divides each forward difference.
Multiplication by $d!$ clears every Newton basis denominator. Then $g$
divides every ordinary coefficient of $d!P/C$, whose content is $d!$.
The small-prime excess can occur: for $A=(1)$, $B=(1,2)$ all the product
values $(1-u)(2-u)$ are even, while $C=1$.

In particular, a common LCM can be represented by projection values,
but taking their joint gcd recovers the original ownership condition
away from the small primes. A bound on a single ambient LCM can lose
that entire condition, as quantified in SCALAR_STRIP_LIMIT.md. When
$u=0$ is included, it gives $D(0)=L_B$; allowing the projective direction
with coefficient of $B$ equal to zero would also give $L_A$, and the
resulting gcd would equal $G$ immediately for every prime. The finite
affine statement above allows an arbitrary initial slope and needs no
endpoint direction.
