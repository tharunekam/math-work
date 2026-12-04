# A residue rank obstruction for the actual squared lengths

Let $S$ be any $n$ distinct points of the real Euclidean plane. Choose a positive scale $b$ for squared lengths. Let $R\subseteq\mathbb R$ be a unital subring containing all entries of the normalized squared-distance matrix $D$, where $D_{ij}=|p_i-p_j|^2/b$. Suppose a unital homomorphism from $R$ to a field maps all the off-diagonal entries to nonzero elements, with at most $k$ different images. Then

\[
 n\le(k+1)^2.
\]

Neither the coordinates nor complex conjugation need to reduce in the chosen field. No general-position assumption enters this bound.

Represent the points by complex numbers $z_i$ and choose $k'$ representatives $a_1,\ldots,a_{k'}$ from the off-diagonal entries for the different images, so $k'\le k$. Set $f(t)=\prod_{i=1}^{k'}(t-a_i)\in R[t]$. For each column $j$, the vector with entries $f(D_{ij})$ is in the complex span of the $(k'+1)^2$ evaluation columns $(z_i^u\bar z_i^v)_i$, $0\le u,v\le k'$. Indeed each power $D_{ij}^h=b^{-h}(z_i-z_j)^h(\bar z_i-\bar z_j)^h$ has the stated expansion. Thus all minors of order $(k'+1)^2+1$ of $(f(D_{ij}))$ vanish. Their entries and determinant expressions are in $R$, so the minors still vanish after applying the homomorphism. The resulting matrix is diagonal with constant nonzero entry $f(0)$ reduced in the field. Its rank is $n$, proving the claim.

If all nonzero normalized squared lengths have the same residue $v\ne0$, this gives $n\le4$. In residue characteristic different from two, in fact $n\le3$. For any four sites, fix anchor $0$ and form the $3$-by-$3$ matrix $G_{ij}=D_{i0}+D_{j0}-D_{ij}$ on the other sites. It is a scaled Gram matrix of three planar vectors, hence its determinant is zero. Its reduction is $v(I+\mathbf1\mathbf1^{\mathsf T})$ and has determinant $4v^3\ne0$, a contradiction.

## A rational geometric progression

Suppose the positive squared distances of $S$ all belong to $bq^{\mathbb Z}$ for any positive rational $q=A/B$ in lowest terms. Then $n\le9$. Choose any prime $p$ dividing $A+B$. It divides neither $A$ nor $B$, so the map $\mathbb Z[1/(AB)]\to\mathbb F_p$ is defined and sends $q$ to $-1$. All off-diagonal entries of $D$ go to $1$ or $-1$. If $A,B$ are both odd, taking $p=2$ gives just one residue and $n\le4$. More generally a prime dividing $A-B$ (when $A\ne B$) gives a single residue and $n\le4$, improved to $n\le3$ if that prime is odd. The $q=1$ case already has one actual positive distance.

Consequently the original half-distance bound holds for the entire family of real general-position sets with squared palette in a scaled integral-power progression of rational ratio, by the established unrestricted small-order bounds. This numerical palette condition is separate from multiplicative rank of the point coordinates. The nine-point cardinality upper bound itself holds even when there are collinear triples.

## Real algebraic ratios

For any positive real $q$ an analogous obstruction applies whenever $q^h-1$ is a nonunit of $R=\mathbb Z[q,q^{-1}]$. Such an element is in a maximal ideal, and in its residue field $q$ is nonzero of multiplicative order dividing $h$. The bound is $n\le(h+1)^2$. Equivalently every $n$-site configuration with this progression satisfies $q^h-1\in R^\times$ for all positive $h$ with $(h+1)^2<n$. In particular at $n\ge18$ the three elements $q-1,q+1,q^2+q+1$ are all units. This criterion is nonvacuous over real algebraic fields. For the golden ratio $q=(1+\sqrt5)/2$, reduction of its monic minimal polynomial $t^2-t-1$ modulo two gives $t^2+t+1$, with nonidentity roots of order three in $\mathbb F_4$. The same holds for $q^2$, so either scaled progression supports at most 16 sites.

There is no automatic bounded-order reduction for all positive algebraic ratios. For any integer $m\ge1$ take $L\ge3$ divisible by $1,\ldots,m$, and consider the monic polynomial $F(t)=(t^L-1)(t-2)+1$. It is negative at $3/2$ because $(3/2)^L>3$ and positive at $2$. A real root $q\in(3/2,2)$ is algebraic and satisfies $(q^L-1)(q-2)=-1$. Every divisor $q^h-1$ of $q^L-1$, $1\le h\le m$, is therefore a unit of $\mathbb Z[q,q^{-1}]$. This only shows the limitation of the residue criterion; it does not construct points with those squared distances.
