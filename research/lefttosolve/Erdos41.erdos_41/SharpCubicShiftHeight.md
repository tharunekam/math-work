# The cubic scale of an exceptional integer shift is sharp

For any finite integer set $A\subset[0,T]$ and any two four-multisets with equal physical sum $S$, write $\Delta Q,\Delta C$ for their differences in square and cube sums. An exceptional real shift $z$ for these two joint labels solves $\Delta C+3z\Delta Q=0$. If the labels differ, $\Delta Q\ne0$ and $|\Delta Q|\ge2$, since $a^2\equiv a\bmod2$. Thus $|z|\le 2T^3/3$. There are primitive eight-site $B_3$ sets with a positive **integer** exceptional shift $z\asymp T^3$. They can be embedded, at the same order of diameter, in primitive $B_3$ sets with size $\gg T^{1/3}$.

## An eight-site certificate

Use the following ordered lists:
$$p=(0,357,2142,7140),\quad q=(320,1637,7262,420),\quad r=(-5,6,-1,0).$$
Among the 330 length-four multisets in the eight entries of $p,q$, there are precisely 329 different sums. The sole repeated value is 9639, from the four entries of $p$ and the four entries of $q$. In particular all three-sums are distinct. These statements can be checked by the 330 iterations in the accompanying verifier.

For any $t\equiv6\pmod {62}$ with $t>44$, form an eight-site set from the four values $tp_i+r_i+5$ and four values $tq_i+5$. All entries lie in $[0,T]$ with $T=7262t+5$. For unequal leading sums, the difference is at least $t$, whereas the absolute difference between any two sums of four offsets is at most $4(6-(-5))=44$. Therefore the sole quartic collision remains exactly the whole $p$ versus whole $q$ relation, since $\sum r_i=0$. Padding a purported collision of triples by a common site shows the row is $B_3$. Its gcd is 1: the entries $357t+11$ and $2142t+4$ have a linear combination equal to 62 up to sign, and $357t+11$ is coprime to 62 for $t\equiv6\bmod62$.

Before adding 5 to all sites, the square-sum difference is exactly 62, using $\sum p_i^2=\sum q_i^2$ and $\sum p_ir_i=0$. The cube-sum difference equals
$$C(t)=90+44982t-11470410t^2-13599456000t^3.$$
Consequently
$$z(t)=-C(t)/186-5$$
is an exceptional shift for the final row. The polynomial has coefficients divisible by 6 and $C(6)\equiv0\bmod186$; as $t\equiv6\bmod31$ this proves $z(t)$ is an integer. Its leading coefficient is positive, so $z(t)\asymp T^3$. At that direction the two different joint labels have the same shifted cubic sum. In every other cubic direction all 330 marked sums are distinct.

## Keeping the collision at critical finite density

Take any prime $b>3$ and let $t=62b^3+6$. A donor $B_3$ block of size $b$ lies in $[0,T]$: use
$$j+(3b)[j^2]_b+(3b)^2[j^3]_b,\qquad 0\le j<b,$$
where residues are in $[0,b-1]$. Equality of three-sums has no base-$3b$ carries and yields equality of the first three power sums over $\mathbb F_b$. Newton's identities recover the monic cubic with those three roots, with multiplicities. This proves the $B_3$ property. The donor's largest site is less than $10b^3<T$.

Apply the comparable-diameter graft with the eight prescribed sites as first block. Since $|D_1|\le28$ and $|D_2|\le\binom{36}2=630$, one retains at least $b/1317$ donor sites and all eight original coordinates in $[0,4T+1]$. Primitivity and the exceptional collision persist in the whole row. Its diameter is comparable to $T\asymp b^3$; this verifies the sharp height exponent even among finite critical-density $B_3$ sets. The construction forces the loss of a genuine joint label at one direction. It gives no lower bound on the fraction of the whole enlarged cloud lost there. [Graft proof](ComparableDiameterGraft.md) · [Exact construction replay](check_sharp_cubic_shift.py)
