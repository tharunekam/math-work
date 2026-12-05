# Four logarithmic finite-field lines in square windows

For every power of two $q\ge32$, put $m=q+2$. This $m$ has an odd prime divisor and is divisible by two, so it is not a prime power. Both $H(m)\ge q$ and $H(2m)\ge2q$ follow from the quadratic Bose construction at $q$ and $2q$. Four independently chosen Bose line pieces at the smaller field size, with a common generator, can contribute at most **$q+19$** marks to any integer Sidon ruler if each piece fits $m^2$ sites. Their deficit against the known large ruler is at least $q-19$, and a construction from these charts reaching $2q$ marks would need at least $(\sqrt{1+8(q-1)/3}+1)/2$ charts. No placement restriction between the windows is needed. The existing lower bounds are proved in the [upstream R3 reduction](https://github.com/lefttosolve2/open-math-agents/blob/7665f8a124fd4882682304c29038b9806944750d/reductions/Erdos30.erdos_30.R3.lean#L53).

## Coincident labels force a repeated distance

Fix a period $V$, a set $D\subset\mathbb Z/V$, and an integer Sidon ruler partitioned into $r$ pieces $S_i$. Suppose $S_i$ lies in an interval of $W_i$ integer sites and all its marks satisfy $x\bmod V\in t_i+\epsilon_iD$, where $\epsilon_i\in\{-1,1\}$. Labels are $d_i(x)=\epsilon_i(x-t_i)\bmod V$. Write $A_i$ for the set of labels actually used in $S_i$ and $W=\max_i W_i$.

* Across all pieces, the number of extra lifts of labels within their own piece is at most $\lfloor(W-1)/V\rfloor$. For each label within a piece, choose a representative. Every other occurrence produces a new unordered pair at a positive distance divisible by $V$. These distances are globally distinct by the integer Sidon property.
* For $i\ne j$, choose one lifted mark $x_i(d),x_j(d)$ per common label. The values $z_d=\epsilon_i x_i(d)-\epsilon_j x_j(d)$ are all in the same residue class modulo $V$ and occupy an interval of diameter at most $W_i+W_j-2$. Moreover they are distinct. An equality at two labels would produce equal absolute distances inside the two disjoint pieces, contrary to Sidonicity. Consequently $|A_i\cap A_j|\le 1+\lfloor(W_i+W_j-2)/V\rfloor$.

Each label in $s\ge1$ of the label sets contributes $s-1\le\binom s2$ to their total size beyond their union. Summing gives
$$
\left|\bigcup_i S_i\right|\le |D|+
\left\lfloor\frac{W-1}{V}\right\rfloor+
\sum_{i<j}\left(1+\left\lfloor\frac{W_i+W_j-2}{V}\right\rfloor\right).\tag{1}
$$
The lemma allows arbitrary integer lifts, different cuts and independently reflected pieces. It requires no Sidon property of the residue pool $D$.

If all $W_i\le V+1$, there is the sharper bound $|D|+1+2\binom r2$. A piece actually spanning $V$ contains both endpoints, which form a pair at distance $V$. There is at most one such piece in a Sidon union. Remove one endpoint there, apply (1) at widths at most $V$, and restore the removed mark.

## All Bose line choices are in one orbit

Fix $F=\mathbb F_q$, $E=\mathbb F_{q^2}$, a primitive generator $g\in E^\times$, and an affine $F$-line $L\subset E$ avoiding zero. The multiplicative action of $E^\times$ on all such lines is regular. Indeed, if $aL=L$, its direction $bF$ gives $abF=bF$, so $a\in F^\times$. Writing $L=c+bF$ with $c\notin bF$, equality gives $(a-1)c\in bF$ and hence $a=1$. There are $(q+1)(q-1)=|E^\times|$ lines avoiding zero. It follows that every one of their logarithm sets modulo $V=q^2-1$ is exactly one translate of $D=\log_g L$. This persists under Frobenius changes $g\mapsto g^{p^k}$, with $p$ the characteristic, because field Frobenius permutes the affine $F$-lines. Inversion of the generator corresponds to reflecting the logarithm. Choosing a genuinely independent generator can change the residue pool and is outside this conclusion.

With $W=(q+2)^2$, $q\ge32$, we have $V\le W-1<2V$ and $2V\le2W-2<3V$. Equation (1) gives at most $q+1+3\binom r2$ marks. At $r=4$ this is $q+19$. With exactly $W=q^2=V+1$, the endpoint refinement improves the four-chart bound to $q+13$.

## Other standard charts

The same counting argument covers Singer's logarithmic charts from all projective lines in $\mathbb P^2(\mathbb F_q)$. A two-dimensional subspace $U\subset\mathbb F_{q^3}$ has stabilizer $\mathbb F_q^\times$ under scalar multiplication. A stabilizing element outside the base field would have degree three and would make $U$ invariant under the full cubic field, which is impossible. The orbit therefore has $q^2+q+1$ projective lines and exhausts them. Their logarithm sets are all translates of one set of $q+1$ labels modulo $q^2+q+1$. At the same parameters, four such pieces contribute at most $q+20$ marks.

For the Welch graph at an odd prime $p$, the group $\mathbb Z/(p-1)\times\mathbb F_p$ is cyclic of order $p(p-1)$. All graphs of $i\mapsto a g^{i+c}+b$ for a common primitive root $g$ and nonzero $a$ are translates of the same $p-1$ labels, since $a$ is a power of $g$. The inverse generator gives a reflected translate. Negate both coordinates of the original graph and shift the exponent coordinate by $(p-1)/2$. Formula (1) again applies. These three applications are separate, each with its own period and label pool. This construction does not resolve the unrestricted approximate-doubling arm.

## Reproduction

Run `python check.py`. It generates every affine line avoiding zero over five explicit odd prime fields and four binary extension fields, up to $q=32$ and independently checks its logarithm set against all translates of a single line. It tests (1) on all 208 normalized Sidon rulers with at least four marks in 14 sites, for all two-color partitions with at least two marks per color up to exchanging colors, four periods, relative phase shifts, and reflections. The final output gives the exact bounds at five composite parameters.
