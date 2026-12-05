# Rank and strict row isolation

For a nonnegative real matrix $W$ with entries $W_{ij}=a_i+b_j+\sum_{t=1}^r f_{ti}g_{tj}$, the two offsets and the $r$ interactions give a factorization through $r+2$ coordinates. The two factors have rows $(a_i,1,f_{1i},\ldots,f_{ri})$ and columns $(1,b_j,g_{1j},\ldots,g_{rj})^\mathsf{T}$. If each diagonal entry exceeds the sum of that row's off-diagonal entries, Gershgorin's theorem gives a nonzero determinant. The two rank inequalities imply $n\le r+2$. The individual offsets and factors can have either sign.

`InteractionRankBridge.lean` derives the needed row dominance from global strict isolation for the Boolean rows in `AbstractIsolation.lean`. It compares all-keep with the feasible unsafe assignment obtained by repairing exactly row $i$. All other rows have identical costs, and the four guards in row $i$ have identical bits in the two assignments. Cancelling these costs leaves precisely $\sum_{j\ne i}W_{ij}<W_{ii}$.

## Equality in the matrix bound

The rank bound can be attained even with positive offsets and pair costs. For $n=3$ and one signed interaction, take

$$
W=\begin{pmatrix}3&1&1\\7&9&1\\7&1&9\end{pmatrix},\qquad
a=(1/2,9/2,9/2),\quad b=(5/2,1/2,1/2),\quad f=g=(0,2,-2).
$$

For $n=m+1$ with $m\ge2$, index the matrix by one center and $m$ leaves. Give the center diagonal entry 1, every leaf diagonal entry $2m$, every leaf-to-center entry 3, and all other entries zero. Add $\varepsilon$ to every entry, with $0<\varepsilon<1/(m-1)$. The center's diagonal surplus is $1-(m-1)\varepsilon>0$, and every leaf's surplus is $2m-3-(m-1)\varepsilon>0$.

Choose row offsets $\varepsilon/2$ at the center and $2+\varepsilon/2$ at the leaves. Choose column offsets $1+\varepsilon/2$ at the center and $\varepsilon/2$ at the leaves. Subtracting the offsets leaves a zero center row and column and the leaf block $D=2(mI-J)$, where $J$ is the matrix of ones. If $D_s$ is column $s$ of that block, then

$$
D=\sum_{s=1}^{m-1}D_s(e_s-e_m)^\mathsf{T}.
$$

Indeed, the first $m-1$ columns agree term by term, and the last column is the negative of their sum. Extending these vectors by zero at the center gives exactly $m-1=n-2$ interactions. This equality construction is a mathematical example accompanying the Lean lower bound. Realizability of the abstract gadget by a Ramsey replacement interface is a separate question.
