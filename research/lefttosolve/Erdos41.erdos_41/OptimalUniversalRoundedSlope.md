# The optimal universal rounded dilation is a bounded rational

Keep the fixed $B_h$ seed and count-separating translation $C=(h+1)(T+1)$ of [ExactUniversalRoundedGraft.md](ExactUniversalRoundedGraft.md). Write $S=\bigcup_{k=1}^h S_k$, $D=\max S-\min S$, and $K=|(h-1)F|=\binom{m+h-2}{h-1}$. The minimum of the universally safe real slopes $\lambda\ge1$ exists. It is a reduced rational $p/q$ satisfying
$$q\le\max\{1,\lfloor(D+h)/K\rfloor\},\qquad p\le2(D+h+1).$$
Thus one can optimize over all real dilations by testing a finite, explicitly bounded collection of integer pairs. In particular the numerator is $O_h(T+1)$ even when there is no height bound depending on the seed cardinality alone.

## Farey reduction

All safe slopes are at least $K$ by circle spacing of the old $(h-1)$-sums, and the integer $U=D+h+1$ is safe since $|(s-t)+Uz|>h$ for every nonzero $z$. Work in an arbitrary integer unit interval $[j,j+1]\subset[1,U]$ with $j\ge K$. For a collision in this interval only integers $1\le|z|\le Z=\max(1,\lfloor(D+h)/j\rfloor)$ can matter. This follows directly from the signed-residue bounds.

For a rational slope represented by a primitive integer vector $(p,q)$, every potential obstruction indexed by $(k,l,s,t,z)$ is excluded if and only if at least one of
$$zp+(s-t+l)q\le l-1,\qquad -zp+(t-s+k)q\le k-1$$
holds. The right sides are nonnegative integers. The zero direction of either linear form is a rational slope with denominator at most $|z|\le Z$ in reduced terms. Divide $[j,j+1]$ at all fractions of reduced denominator at most $Z$. Adjacent fractions $a/b<c/d$ are Farey neighbours, so $bc-ad=1$. Thus every integer vector with slope strictly between them has a unique expression $A(a,b)+B(c,d)$ with positive integers $A,B$. Each of the relevant forms has constant weak sign on this cone: an internal zero would have supplied another fraction of denominator at most $Z$.

Take any universally safe rational inside the cone. For each indexed obstruction, choose a satisfying linear inequality. If the form is nonpositive on the cone, both bounding primitive vectors satisfy the inequality. If it is nonnegative, its value on each bounding primitive vector is at most its value at $A(a,b)+B(c,d)$ because $A,B\ge1$. Hence **both Farey neighbours are universally safe**. For a safe irrational slope in the same cone, the exact irrational criterion says that a form on each indexed disjunction is nonpositive. Its sign on the cone again certifies both endpoints. If the given slope was already a partition point, its denominator is at most $Z$ directly.

Every safe slope in $[K,U]$ can therefore be rounded down to a safe rational with $q\le\max(1,\lfloor(D+h)/K\rfloor)$. The finite pool has a least safe value, which is also the least safe real value. If the minimum is an integer the numerator is at most $U$. Otherwise it lies in $[j,j+1]$ with $j\ge1$ and $q\le(D+h)/j$ (an interior nonintegral minimum cannot have $Z=1$). Thus $p\le(j+1)(D+h)/j\le2(D+h)$. [Exact rational test and donor synthesis](exact_rounded_graft.js)

The graph of good slopes need not be monotone up to its eventual ray. Testing only integers can miss the optimum. The exact enumerator below checks the full proven height range below a running safe upper and reports each new minimum. [Enumerator](minimum_rounded_graft.js) · [Small seed results](receipts/minimum-rounded-graft.json)
