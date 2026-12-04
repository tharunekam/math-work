# The anchorless class and class 304 on the coefficient-six curve

On the degree-15 pair field let $C_3$ be the smooth quartic $w^2=V(T)/\delta_3$, with $V$ monic, and let $E_3$ be its Jacobian. Write $b$ for the 2-Selmer class of this covering. The Cassels–Tate value on $E_3$ of $b$ against the class $c$ of mask 304 is zero. These two classes are independent in the 2-Selmer group. This computation concerns the anchorless quartic. The earlier coordinate-free computation concerns $c$ and $h_{40}$ on the distinct curve $E_{43}$.

## Why the three symbols evaluate this specific pairing

In the nine presentations of [the transfer calculation](../extra-symbols/EXTENDED_SELMER.md), $304=2^4+2^5+2^8$. The three summands are the Kummer classes of the second control on the pointed twist 5, the second on twist 6, and the third on twist 58. Their sum belongs to the common 2-Selmer group of $E_0,E_3$. The individual summands only need to define global cohomology classes.

For each summand let $P$ be the control on its source twist $E_m$, using its base point as origin. Let $a$ and $a_0$ be the original quartic coordinates of the control and its origin. On $C_3$ use the algebra $(\delta_3/\delta_m,(T-a)/(T-a_0))$. To identify its class, work over the quadratic extension of character $\chi=\delta_3/\delta_m$. The source and target quartics are then isomorphic. The divisor $D$ given by the difference of the two marked points satisfies

$$
 D+\sigma D=\operatorname{div}((T-a)/(T-a_0)).
$$

This extends the cyclic algebra to the smooth projective curve. Its image in $H^1(K,\operatorname{Pic}\overline C_3)$ is represented by the cocycle sending the character coset to the degree-zero divisor class of $D$. Indeed the boundary of this lifted divisor cochain is the displayed principal divisor on that coset squared. Under the twisted Jacobian identification, the degree-zero cocycle has values zero and $P$. It equals the image of the source Kummer class. If $2U=P$, subtract from $gU-U$ the boundary $\chi(g)gU-U$ under the twisted action. The difference is zero when the character is trivial and $2gU=P$ otherwise. The sign of a two-torsion value is immaterial. Hence the sum of the three algebras represents $c$ for the Brauer evaluation on $C_3$. The comparison with the Cassels–Tate pairing uses the locally soluble genus-one curve and the locally trivial sum $c$. [Fisher, *On binary quartics and the Cassels–Tate pairing*, §4, equations (9)–(10)](https://www.dpmms.cam.ac.uk/~taf1000/papers/bq-ctp.pdf)

## The local points and contributions

At all thirty places over $2,3,5,7,71,2141$ the verifier checks that $\delta_3$ is a square. Both infinities of the monic quartic are then rational and the quotient $(T-a)/(T-a_0)$ evaluates to one. The same argument applies at all three real places. At complex places the Brauer group vanishes.

At a good odd place outside this support both twisting characters have even valuation, and the reduction of $V$ is separable. If the relative character is split its contribution is zero. Otherwise it is the unramified quadratic character, so the bit is the parity of the valuation of the function. When $T,a$ are integral with distinct reductions, $T-a$ is a unit. If their reductions agree, then the common residue is a simple root of $V$, since nonzero residue values on the two relatively nonsquare twists cannot agree. In particular $v(T-a)=v(V(T)-V(a))$. The latter difference, after removing square scales and the fixed even valuation of $\delta_3$, is a norm from the unramified quadratic extension, with even valuation. These rules hold for the reference abscissa $a_0$ as well. If $T$ is integral and $a$ is nonintegral the valuation is $v(a)$. If $T$ is nonintegral, monicity forces $\delta_3$ square locally, so the relatively nonsquare source twist has only integral abscissas and the quotient has valuation zero. The same computation applies by continuity at a zero or pole using other points in the local residue disk. Local solubility at these places was established in the [anchorless covering proof](../mask3/CLASS3_UNRAMIFIED.md).

Thus the odd valuations outside the bad support can be found from the exact denominators, the prime ideal decomposition and the local character at each place. The three rows of the replay report respectively two nontrivial bits at $(37,2),(3209,3)$, none, and two at $(23,1),(2131,1)$, in PARI prime order. All three row totals are even.

Together with the previously evaluated $b,h_0$ entry and alternation, $b$ annihilates the full observed three-dimensional subspace $\langle b,h_0,c\rangle\subset\operatorname{Sel}_2(E_3)$. The entry for $h_0,c$ on $E_3$ remains undetermined here. In particular the restricted alternating matrix can have rank zero or two. This calculation does not establish solubility of $C_3$ over the pair field.

## Reproduction

Run the following from this directory with PARI/GP 2.17.2. Check the process exit code, empty stderr, and byte agreement of stdout with `receipt.txt`.

    gp -fq -s 560M ../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp verify.gp
