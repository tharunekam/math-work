# Rare distances from collinear lattice marks of bounded span

Suppose an $n$-point planar set contains $j\ge2$ marked collinear sites. Assume a similarity sends them to $(i,0)$ with distinct $i\in\{0,\ldots,M\}$. The finite set of indices can have arbitrary gaps. Define
$$
 H(M)=2\max_{1\le d\le256(M+1)^6}\tau(d),
$$
where $\tau$ counts the positive divisors. Let $R$ count positive distances carried by at most $n$ unordered pairs of sites. Then
$$
                     R\ge j-1-4\sqrt{H(M)n}. \tag{1}
$$
In particular, if $M\le n^K$ for a fixed $K$ and $j\ge n^{1/2+\varepsilon}$ for a fixed $\varepsilon>0$, then $R\ge(1-o(1))j$. A full equally spaced $j$-point set has exactly $j-1$ rare lengths, so the leading coefficient cannot increase uniformly. The span restriction is part of the theorem.

## Integer differences between and within horizontal cosets

Partition the site set into ordinary cosets: two sites are in the same coset when their heights coincide and their horizontal coordinates differ by an integer. Write their populations as $h_1,\ldots,h_s$. All old lengths of the marked sites are positive integers at most $M$. Two sites at the same height which realize an old length lie in the same ordinary coset.

Take two cosets at different heights. Let $v\ne0$ be their height difference and let $t\in[0,1)$ be a representative horizontal shift. A signed offset $i\in\mathbb Z$ can yield an old length only if
$$
                  (i+t)^2+v^2=k^2,\quad 1\le k\le M.
$$
With two different hit offsets $i_1,i_2$, subtraction gives $2(i_1-i_2)t\in\mathbb Z$. Since $|i_j+t|\le M$, this supplies a positive integer $d\le4M$ with $dt\in\mathbb Z$. In turn $N=d^2v^2$ is a nonzero positive integer at most $16M^4$. The ordered factorization
$$
 [dk-d(i+t)]\,[dk+d(i+t)]=N
$$
recovers $i$. There are at most $2\tau(N)\le H(M)$ possible signed offsets. With at most one hit offset the same bound holds trivially. Each offset contributes at most $\min(h_i,h_j)$ site pairs, even for arbitrary gaps within the cosets.

Now write $P$ for the number of frequent old lengths. On one horizontal coset of $h$ sites, orient internal pairs toward the larger coordinate. The point in position $i$, numbered from one, has at most $\min(P,h-i)$ outgoing edges across the $P$ lengths together. Compared with the budget $Ph$, this leaves a deficit at least
$$
 \begin{cases}P(P+1)/2,&h\ge P,\\hP-h(h-1)/2,&h<P.\end{cases}
$$
Both are at least $(P/2)\min(h,P)$. All $P$ frequent lengths together need more than $Pn$ edges. Their remaining edges must cross different heights. Consequently
$$
 \frac{P}{2}\sum_i\min(h_i,P)\le H(M)\sum_{i<j}\min(h_i,h_j).
$$
For $P>0$, each row satisfies $\sum_{j\ne i}\min(h_i,h_j)\le\min(sh_i,n)\le\max(s,n/P)\min(h_i,P)$. Summing rows counts each coset pair twice. We obtain
$$
                    P\le\max\{H(M)s,\sqrt{H(M)n}\}.       \tag{2}
$$

## Comparing two observer rows

For a site $(a,h)$ observe all squared distances $(i-a)^2+h^2$ on the $j$ marked indices. Group ordinary cosets further by allowing independent signs of the height and horizontal coordinate. Concretely the two observers $(a,h),(b,s)$ belong to the same class exactly when $h^2=s^2$ and either $a-b$ or $a+b$ is integral. Thus $s_{\rm cosets}\le4g$ for $g$ occupied observer classes. A row has at most two sites per squared-distance value. For observers in different classes with $h^2=s^2$, the two rows have no common value, since equality would imply $i-a=\pm(k-b)$.

If $h^2\ne s^2$, every common ordered pair of indices satisfies
$$
 (i-k-a+b)(i+k-a-b)=s^2-h^2\ne0.                          \tag{3}
$$
The two affine factors are independent, so any line meets this hyperbola at at most two points. With at least three pairs, choose three noncollinear pairs. The expanded equations have unknowns $2a,2b$ and $a^2-b^2+h^2-s^2$ and coefficient columns $i,k,1$, up to signs. By Cramer's rule there is a nonzero signed determinant $\Delta$ and integers $A,B,D$ with
$$
 2a=A/\Delta,\quad 2b=B/\Delta,\quad
 a^2-b^2+h^2-s^2=D/\Delta.
$$
The elementary three-by-three determinant bounds are $|\Delta|\le6M^2$, $|A|,|B|\le6M^3$, and $|D|\le6M^4$, since $|i^2-k^2|\le M^2$. Multiplying (3) by $4\Delta^2$ gives
$$
 [2\Delta(i-k)-A+B]\,[2\Delta(i+k)-A-B]
       =A^2-B^2-4\Delta D .
$$
The right side is a nonzero integer of absolute value at most $216M^6$. The factors determine both $i$ and $k$. Thus distinct observer classes have at most $H(M)$ ordered coincidences. No height or horizontal coordinate of an observer was assumed rational.

## Finishing the bound

Let $D$ denote the number of all positive distance values and $Z=D+1$. Choose one actual site per observer class. Including zero accommodates a representative among the marked sites. Cauchy gives
$$
             j^2 g\le Z(2j+H(M)(g-1)).
$$
If $R\ge j-1$ the conclusion already holds. Otherwise the unrestricted pair budget gives $Z\le n/2+R\le3n/2$. If $j\le4\sqrt{H(M)n}$, (1) follows from $R\ge0$. Otherwise $H(M)Z<3j^2/32$, so $g\le2Zj/(j^2-H(M)Z)<4n/j$ and $s_{\rm cosets}\le4g<16n/j$. In (2) this gives $P\le4\sqrt{H(M)n}$. An endpoint of the marked set realizes $j-1$ distinct positive old lengths. At most $P$ of them are frequent, proving (1).

For completeness, $\tau(m)\ll_\eta m^\eta$ for each $\eta>0$: for primes $p\ge2^{1/\eta}$ one has $a+1\le2^a\le p^{\eta a}$, and for each of the finitely many smaller primes the supremum of $(a+1)p^{-\eta a}$ is finite. Multiply the prime-power inequalities. Therefore $H(M)=M^{o(1)}$ as $M\to\infty$, which yields the stated polynomial-span asymptotic. This is an ordinary proof. It makes no assertion about lattice marks of unbounded span or about arbitrary collinear marks.

## Exact replay

The companion program exhausts integer anchor triples in seven square windows and verifies the recovered rational hyperbola by its integral factors at every possible site pair. Across 317,108 triples, this yielded 139,584 distinct nondegenerate charts counted across those windows and 436,740 ordered matches. A separate signed-offset test covered 68,049 hits on 28,798 nonzero-height instances. The planar double count was checked on 25 configurations, 49,553 unordered edges and 41 frequent old labels. Run `node replay.mjs` to reproduce these counts. HorizontalForwardDeficit.lean supplies a separate Lean source for the finite ordered-row deficit; no stock verdict or complete formal proof of the line theorem is claimed here.
