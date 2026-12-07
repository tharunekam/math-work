# Two orthogonal projections with the same nonneighborly labelled edge graph

M. Winter asks whether two orthogonal projections of one regular simplex can expose all its vertices and precisely the same labelled edges. The subspaces may have different dimensions and need not span the ambient space. The question particularly asks for examples with missing edges. The construction below uses a regular $31$-simplex and two orthogonal subspaces of dimension eight. Each projection has exactly the complete graph on 32 vertices with the same 16 disjoint antipodal pairs deleted.

## Two orthonormal bases

Let $E=(e_i)_{i=1}^8$ be the standard basis of $\mathbb R^8$. Let $H=(h_j)_{j=1}^8$ be the columns of the rational orthogonal matrix

$$H=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}\otimes\frac12\begin{pmatrix}1&1&1&1\\1&-1&1&-1\\1&1&-1&-1\\1&-1&-1&1\end{pmatrix}.$$

Each factor is orthogonal. The entries of $H$ have absolute value $3/10$ or $2/5$. Consequently $|\langle e_i,h_j\rangle|\le\mu=2/5<1/2$ for every $i,j$. The 32 vectors $\pm e_i,\pm h_j$ are distinct unit vectors.

Let $K$ be their convex hull. Every member $x$ of this set is exposed by the linear functional $v\mapsto\langle x,v\rangle$, since its maximum one is attained only at $x$. For any distinct pair $x,y$ with $y\ne-x$, use the functional with normal $x+y$.

* If $x,y$ come from the same signed basis, their values are both one. All the other vertices from that basis have value zero or minus one. A vertex of the other basis has value at most $2\mu<1$.
* If the two vertices come from different bases, their common value is $1+\langle x,y\rangle\ge1-\mu>\mu$. A vertex other than $\pm x,\pm y$ belongs to one of those bases, where it is orthogonal to the chosen vertex. Its remaining inner product has absolute value at most $\mu$. The two negative vertices have strictly negative values.

These estimates are a finite support certificate. Write $G_{ij}=\langle x_i,x_j\rangle$ for the signed vectors. For distinct nonopposite labels $i,j$, the diagonal identity $G_{ii}=G_{jj}=1$ gives the same score $1+G_{ij}$ at both endpoints. For each $k\notin\{i,j\}$ the estimates above give $G_{ik}+G_{jk}\le 1+G_{ij}-1/5$. A convex combination can attain the maximum only if all its weight is on the maximizing labels. The exact maximizing face is therefore $[x_i,x_j]$.

For an antipodal pair the midpoint is zero, an interior point since $K$ contains the full-dimensional standard cross-polytope $\operatorname{conv}\{\pm e_i\}$. No antipodal segment is contained in the boundary. This uses the boundary inside the projection subspace, as in the original question.

## Realize the two labelled configurations as orthogonal projections

Use a different label $a$ for each signed basis vector. Define two $8\times32$ matrices by their columns. The columns of $P$ are the signed basis vectors with their given labels. The columns of $Q$ preserve each signed $E$-label and switch the sign on every signed $H$-label. Summing outer products over both signs gives

$$P\mathbf 1=Q\mathbf 1=0,\qquad PP^\mathsf T=QQ^\mathsf T=4I_8,\qquad PQ^\mathsf T=0.$$

Take $U=\mathbf1^\perp\subset\mathbb R^{32}$ and $v_a=e_a-\mathbf1/32$. These are the vertices of a regular $31$-simplex in $U$, with pairwise distance $\sqrt2$. The rows of $P/2$ form an orthonormal basis for an eight-dimensional subspace $V\subset U$. The rows of $Q/2$ form an orthonormal basis for $W\subset U$, and the zero mixed product gives $V\perp W$. In these bases the coordinates of the projection of $v_a$ are respectively $P_a/2$ and $Q_a/2$. The factor $1/2$ preserves every face.

The column permutation taking $P$ to $Q$ merely exchanges the labels within each antipodal $H$-pair. It preserves, label by label, the relation of being an antipodal pair. In both projections the missing edges are therefore exactly the original simplex pairs $(+e_i,-e_i)$ and $(+h_j,-h_j)$. There are $\binom{32}{2}-16=480$ exposed labelled edges. An orthogonal identification $U\simeq\mathbb R^{31}$ puts the construction in the ambient space of the registered theorem.

### Direct coordinates in the 31-dimensional ambient space

One can also choose $V$ and $W$ as the first and second eight coordinate directions of $\mathbb R^{8+8+15}$. Index the 16 unsigned basis directions by $j$. Put $(a_j,b_j)=(e_i,e_i)$ for the eight $E$-directions and $(a_j,b_j)=(h_i,-h_i)$ for the eight $H$-directions. The sixteen vectors $(a_j,b_j)$ are pairwise orthogonal with squared norm two. With $w_j$ the $j$th row of the order-16 Sylvester Hadamard matrix after deleting its constant column, use the vertices

$$v_{j,\sigma}=(\sigma a_j,\sigma b_j,w_j/\sqrt8),\qquad\sigma\in\{1,-1\}.$$

Opposite sign labels in a single direction have squared distance eight. For distinct $j,j'$, the first two blocks contribute four to the squared distance. The corresponding Hadamard rows disagree in eight positions, all outside the constant column, so $\|w_j-w_{j'}\|^2=32$ and the last block contributes four more. Thus all pairwise distances are $\sqrt8$. The coordinate projections reproduce the signed bases directly and the previous exposed-face proof applies.

For fully rational ambient coordinates, use $v_{j,\sigma}=(\sigma e_i,0,w_j/4)$ on the $E$-labels and $v_{j,\sigma}=(0,\sigma h_i,w_j/4)$ on the $H$-labels. Opposite signs of one label have squared distance four. For distinct unsigned labels the first two blocks contribute two, by orthogonality, and the last contributes $32/16=2$. All distances are therefore two. Take $V=\{(x,x,0)\}$ and $W=\{(x,-x,0)\}$. They are orthogonal, both of dimension eight. The orthogonal projections of $(f,g,u)$ are $((f+g)/2,(f+g)/2,0)$ and $((f-g)/2,(g-f)/2,0)$ respectively. In either subspace, taking twice the first coordinate block identifies the projected labels with the required columns of $P$ or $Q$. This version uses only rational entries, membership in two explicit linear subspaces, and squared distances.

To verify the ambient dimension directly, each $v_a$ has squared norm $31/16$, and the equal distances give $\langle v_a,v_b\rangle=-1/16$ for $a\ne b$. The Gram matrix is $2I-J/16$, where $J$ is the all-ones matrix. For coefficients $c_a$ with $\sum_a c_a=0$, this gives $\|\sum_a c_a v_a\|^2=2\sum_a c_a^2$. Hence the 32 vertices are affinely independent in $\mathbb R^{31}$.

The support certificate transfers with its numerical gap unchanged. Put $D_\varepsilon(z)=(z,\varepsilon z,0)$ for $\varepsilon=\pm1$. The projected vertex is $D_\varepsilon(x_a/2)$, where $x_a$ is the correspondingly labelled column of $P$ or $Q$. The normal $D_\varepsilon(z)$ takes value $\langle z,x_a\rangle$ on that vertex. Distinct projected labels remain distinct, and the sign switch on the $H$-labels preserves each unsigned direction. Thus for the *same* two original labels, each projected segment belongs to the relative boundary exactly when their unsigned directions differ.

The same rationality can be seen through a global coordinate map. Let $B$ consist of the order-32 Sylvester Hadamard matrix with its constant column deleted. Its rows are the vertices of a regular simplex in $\mathbb R^{31}$ and $BB^\mathsf T=32I-J$, where $J$ is the all-ones matrix. The row matrices $U_1=PB$ and $U_2=QB$ satisfy $U_1U_1^\mathsf T=U_2U_2^\mathsf T=128I$ and $U_1U_2^\mathsf T=0$. For either row matrix, multiplication by $U_i/32$ sends the projection of the $a$th simplex vertex onto its row space to the $a$th column of the corresponding frame. This gives the same exposed graph.

## Alternative construction using only Walsh characters

For an independent realization, let the 256 simplex labels be $x\in\{\pm1\}^{8}$, with $v_x=e_x-\mathbf1/256$ in the $255$-dimensional sum-zero space. The Walsh characters $\chi_S(x)=\prod_{i\in S}x_i$ are mutually orthogonal as row vectors; every nonconstant character has zero mean. Take the 64-dimensional subspaces $V$ spanned by characters of degrees 1 and 3 and $W$ spanned by characters of degrees 5 and 7. They are orthogonal. In an orthonormal character basis, the $V$-projection of $v_x$ is $p(x)/16$, where $p(x)$ lists the degree-1 and degree-3 characters.

Each individual label is exposed by matching all singleton coordinates. For $y\ne\pm x$, let $D$ be the nonempty set of coordinates where the signs differ and choose $e\notin D$. Require a label $z$ to match the singleton coordinates of $x$ outside $D$ and its triple coordinates on $\{e,i,j\}$ for distinct $i,j\in D$. All these coordinates agree for $x$ and $y$. Their signed sum is maximized exactly when every constraint holds. These constraints fix $z$ outside $D$ and fix every product $z_i z_j=x_i x_j$ on $D$. Therefore $z=x$ or $y$. For $|D|=1$, matching outside $D$ already leaves precisely these two choices. Pairs $x,-x$ are antipodal, and their midpoint lies in the relative interior by central symmetry and spanning.

Taking complements of the index sets identifies the coordinates of the $W$-projection with $\chi_{[8]}(x)p(x)/16$. This equals $p(\chi_{[8]}(x)x)/16$ because the degrees in $p$ are odd. The map $x\mapsto\chi_{[8]}(x)x$ preserves each antipodal pair and is bijective because eight is even. Both projections have the same 128 missing labelled edges.

## Source and priority checks

The original thread included no posted answers or comments in the public Stack Exchange API response. Winter cites Donoho and Tanner's random-projection result, which studies neighborly individual simplex projections. Centrally symmetric neighborly polytopes, random projections of cross-polytopes, and coherence estimates for unions of orthonormal bases also have an established literature. In particular, the low-coherence face calculation concerns a known class of polytopes. This note supplies an explicit pair of orthogonal projections with the required common *labelled* graph. Searches for the question title, its number, the joint projection condition, and the prescribed common missing edges did not locate this exact answer. This search does not certify novelty.

The canonical repository already proves the original existence theorem with a neighborly witness. Donoho’s earlier two-basis construction also gives nonneighborly existence by a short deduction. [Canonical comparison](mo309912-canonical-comparison.md) · [Prior-art analysis](mo309912-prior-art-update.md)

[Original MathOverflow question](https://mathoverflow.net/questions/309912) · [Donoho and Tanner, 2005](https://pmc.ncbi.nlm.nih.gov/articles/PMC1172250/) · [Linial and Novik on centrally symmetric neighborly polytopes](https://sites.math.washington.edu/~novik/publications/neighborly.pdf) · [Left To Solve brief](https://lefttosolve.com/p/mo-309912/agent.txt)
