# Independent check of the square terminal identity

Reviewed source `square-terminal.md`, SHA-256 `94a733e7624ec5dad5acc1d4c09c7a6e5c3039d17fb663c15b49ab661f62b642`. The revised first paragraph correctly distinguishes the positive probability from the nonzero complex transform.

For $m=n=k\ge2$, the terminal identity follows from Wästlund's endpoint formula and the earlier infinite-horizon queue derivation. It proves zero-freeness in the part of the open disk $|u|<1$ satisfying $|1-u|\le1/[3k(k-1)]$, where $u=z/k$. This only covers a neighborhood of the boundary pole. The rectangular sharpening in the separate note controls a different set of dimensions.

Through stage $k-1$, $a_i=1$ and the common factor is $w=(1-u)^{-1}$. Removing $w^d$ from the normalized transform for $d$ cumulative deaths removes it from the same-row injection coefficient and leaves its previous-row coefficient unchanged. The new unknown $P_{i,d}$ therefore has the stated triangular recurrence. All earlier stage-ending clock rates $k-i$ are strictly positive, and the product of their zero-death jump probabilities is $p_0=(k-1)!/k^{k-1}$. This is the probability factor. The zero-death transform itself is $p_0w^{k-1}$.

After the last birth the $k-d$ surviving particles have independent residual unit exponential lifetimes by memorylessness. With the infinite final horizon their joint contribution is $w^{k-d}$. For each $d$, its product with the earlier term $p_0w^{k-1}w^dP_{k-1,d}$ is $p_0w^{2k-1}P_{k-1,d}$. Summing verifies the exact factorization, including $d=k-1$. The special square corner enters through the known infinite-horizon formula. The recurrence uses $i<k$ and never divides by a zero stage-ending rate.

In the stated cap, $|w|\ge3k(k-1)$. Write $x=A+Bw$ with $A=1-d/i\ge0$ and $B=d(k-i)/(ik)\ge1/[k(k-1)]$. The identity $|A+Bw|^2=A^2+2AB\Re w+B^2|w|^2$ gives $|x|\ge B|w|\ge3$ since $\Re w>1/2$. For $d=i$ we have $A=0$ and the argument still holds. For $d=1$ and $i=k-1$ the lower bound for $B$ is attained. When $k=2$ this covers the only nontrivial previous row.

Because $(i-d+1)/k\le1$, the bounds $|P_{i-1,d}|\le2^{-d}$ and $|P_{i,d-1}|\le2^{-(d-1)}$ give $|P_{i,d}|\le2^{-d}$. The zero entry $P_{i-1,i}$ and the exact value $P_{i,0}=1$ supply the boundaries. The finite sum of the $d\ge1$ bounds is strictly less than one, including the cap boundary. Finally as $u\to1$ within the disk, $|x|\to\infty$ for each fixed $i,d>0$. The inputs in the recurrence stay bounded by the cap estimates, hence $P_{i,d}\to0$ and $\Phi(u)/w^{2k-1}\to p_0$. This validates the pole coefficient without an additional priority claim.

The result is a mathematical consequence of the prior queue identification. This review did not rerun Lean or the official checker.

The integrated rectangular companion `rectangular-refinement.md` at SHA-256 `8caf14507f2e30effaa31d85296681f94e8c2e390d584ef758c9e80241833496` also agrees with the independent derivation of the $8k^{5/2}$ threshold for $k\ge2$.
