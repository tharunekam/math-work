# Two affine classes of maximum 2-caps in dimension six

Let $K=\mathbb F_{27}$ and consider the graphs of $f(x)=x^2$ and $g(x)=x^4$ in $K^2$. Both have 27 points. For each $a\ne0$ their derivatives are affine permutations. The linear part for $x^2$ is $x\mapsto2ax$. For $x^4$ it is $x\mapsto ax^3+a^3x$. A nonzero element of its kernel would satisfy $(x/a)^2=-1$, which is impossible because $|K^\times|=26$ is not divisible by four.

A graph with this derivative property has every ordered difference with nonzero first coordinate exactly once and misses every nonzero vertical difference. Consequently both are Sidon sets, equivalently 2-caps over $\mathbb F_3$. Every Sidon set of $k$ points in this group satisfies $k(k-1)\le728$, which forces $k\le27$.

An affine equivalence of the two graphs would preserve the unique vertical linear space obtained by adjoining zero to their missing differences. It would have the form $(x,y)\mapsto(Ax+a,Cx+By+b)$ with $A,B$ invertible $\mathbb F_3$-linear maps. Taking the second differences of the coordinate functions removes the affine terms. Thus the three-dimensional linear spaces of symmetric bilinear component forms would be congruent, with the output basis change permuting all nonzero forms in a space.

For the square graph these forms are $B_u(x,y)=\operatorname{Tr}(2uxy)$ for $u\in K$. At any nonzero base form $B_v$ the resulting operators $B_v^{-1}B_u$ are scalar multiplications by $u/v$. They all commute. Simultaneous congruence changes the normalized operators by a single similarity, preserving this property.

For the fourth-power graph the forms are $B_u(x,y)=\operatorname{Tr}(u(x^3y+xy^3))$. Under the nondegenerate trace pairing they correspond to
\[
 L_u(x)=u x^3+(u x)^9.
\]
With $T(x)=x+x^3+x^9$, one has $T^2=0$ and $L_1=T-I$, so $L_1^{-1}=-I-T$. Take a root $\alpha$ of $X^3-X-1$. Relative to the ordered basis $(1,\alpha,\alpha^2)$ the two normalized operators $A=L_1^{-1}L_\alpha$ and $B=L_1^{-1}L_{\alpha^2}$ have matrices
\[
 A=\begin{pmatrix}1&1&1\\1&1&0\\0&1&1\end{pmatrix},\qquad
 B=\begin{pmatrix}1&0&1\\2&1&1\\1&2&0\end{pmatrix}.
\]
Their products satisfy $AB(\alpha)=\alpha$ and $BA(\alpha)=2+\alpha$. Hence the two graphs cannot be affinely equivalent.

Huang, Tait and Won ask in Question 3.7 whether all maximum 2-caps are affinely equivalent in each even dimension. The dimension-six pair disproves that assertion. The two functions already appear as distinct CCZ classes in the classification literature. The argument above gives a direct inequivalence witness. The question of which further maximum Sidon sets have an additive subgroup as their set of missing differences is separate.

* Y. Huang, M. Tait and R. Won, *Sidon sets and 2-caps in $\mathbb F_3^n$*, Involve 12 (2019), 995–1003, Question 3.7. https://doi.org/10.2140/involve.2019.12.995
* S. Andreoli et al., *On a classification of planar functions in characteristic three*, Cryptography and Communications 17 (2025), 823–853. https://doi.org/10.1007/s12095-025-00781-y
