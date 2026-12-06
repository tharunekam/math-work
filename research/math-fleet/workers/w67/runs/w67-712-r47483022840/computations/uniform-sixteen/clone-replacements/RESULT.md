# Clone cuts for the sixteen-colour residual

Let an admissible template have $E=334$ ordinary triples and $A=91$ directions. Its score is $B=2E+A=759$. For distinct colours $i,j$, let $a_{ij}$ be the indicator of the direction from $i$ to $j$, $c_{ij}$ their ordinary codegree, and $P_{ij}=c_{ij}+a_{ij}+a_{ji}$. Write $D_i,d_i,b_i$ for ordinary degree, outdegree and blank degree. In the notation of residual-91-holes.md, $P_{ij}=8+q_i+q_j-\delta_{ij}$.

For integral clone multiplicities $w_i$, the score of the expanded template is
$$
 F(w)=2\sum_{\{i,j,k\}\in E} w_iw_jw_k+\sum_{i\to j}w_i^2w_j .
$$
Between copies of one colour the direction is blank. For each old direction $i\to j$, its contribution consists of $w_iw_j$ cloned directions and $\binom{w_i}{2}w_j$ ordinary triples, each of score two. An ordinary triple on three different old colours contributes all its cloned triples. Any forbidden four-position word among the copies would project to a forbidden word of the original.

## Two-colour replacements at order sixteen

Set $w_i=1+s, w_j=1-s$, leaving all other weights one. Expansion gives
$$
 F=759+(L_i-L_j)s+K_{ij}s^2+C_{ij}s^3,
$$
where $L_i=2D_i+d_i+15-b_i=137+b_i+2q_i+u_i$, $K_{ij}=d_i+d_j-2P_{ij}$, and $C_{ij}=a_{ji}-a_{ij}$.
At $s=1,-1$ this produces two ordinary sixteen-colour templates, each subject to the previously derived score cap of 759. Hence
$$
 |L_i-L_j+C_{ij}|\le 2P_{ij}-d_i-d_j .
$$
In particular, for every **ordered** pair the deleted colour $j$ obeys
$$
 2\delta_{ij}\le 4+4q_j+b_j-b_i-2u_i+a_{ij}-a_{ji}.
$$
At equality the replacement again has score 759, so its ordinary count must be 334. That count is $334+D_i-D_j-c_{ij}+d_i-a_{ij}$. If this differs from 334, integer rounding tightens the corresponding inequality by one.

## Three-colour replacements at order fifteen

Duplicate colour $i$ and remove two distinct other colours $j,k$. Put $e=1_{\{i,j,k\}\in E}$. The resulting ordinary count and score are
$$
 E'=334+D_i-D_j-D_k-c_{ij}-c_{ik}+c_{jk}+e+d_i-a_{ij}-a_{ik},
$$
$$
 B'=759+L_i-L_j-L_k+d_i+d_j+d_k-2P_{ij}-2P_{ik}+2P_{jk}
       +2e+C_{ij}+C_{ik}-a_{jk}-a_{kj}.
$$
Both expressions follow by expanding the score, or by deleting the two vertices and counting the ordinary triples incident to the new copy. The replacement meets $E'\le275$, $B'\le625$, and $13B'\le7575+2E'$. At $E'=274$ the complete 280-parent orientation search gives $B'\le623$. These inequalities apply to all 1,680 choices of $i,\{j,k\}$ in a purported sixteen-colour example.

## Additional rational cuts using the published upper bound

Jeong, Park, Im, Lee and Yang give $U=14993367693127837/26880000000000000$ for the ordinary tetrahedron Turán density. Independent colour sampling applied to rational template weights gives $3F(w)\le U(\sum_iw_i)^3$. This section uses that external bound as a premise. The authors record two compiler-trust axioms in their certificate's audit. The preceding two finite reductions use only the stated finite score and enumeration premises.

At $s=\pm1/2$ in the pair expansion, $8(U\,4096/3-759)=20.543\ldots$. Integer rounding yields
$$
 |4(L_i-L_j)+C_{ij}|+2K_{ij}\le20 .
$$
Perturbing one weight to $1+t$ gives $3(759+tL_i+d_it^2)\le U(16+t)^3$ for rational $t\ge-1$. The fork budget implies $2\le d_i\le9$, since $u_i^2+|-5-u_i|\le17$. The supplied exact-arithmetic replay gives upper bounds on $L_i$ of 151,150,150,149,148,147,146,144 at outdegrees 2 through 9. For example $d_i=9$ allows $L_i\le144$ by setting $t=2$. This excludes any such row with $b_i+2q_i\ge5$.

Run `python3 check_clone_cuts.py`. It independently builds the cloned graph and counts its triples and directions. It verifies every admissible labelled template through four colours, both integer replacement formulas, the two rational perturbations at each outdegree, and the half-step rounding. These are necessary constraints on the 91-direction case.
