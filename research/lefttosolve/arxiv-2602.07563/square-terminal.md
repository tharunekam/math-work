# Normalizing the infinite terminal stage in the square problem

Let $k=m=n\ge2$, $u=z/k$ and $w=(1-u)^{-1}$. Use the [normalized queue recurrence](queue-cayley.md) through stage $k-1$, where the finite-horizon zero-death contribution is nonzero and its path probability is positive. Write $P_{i,d}=w^{-d}Q_{i,d}$. Then $P_{i,0}=1$ and, for $1\le d\le i<k$,
$$
 x_{i,d} P_{i,d}=P_{i-1,d}+\frac{i-d+1}{k}P_{i,d-1},\qquad
 x_{i,d}=1-\frac di+\frac{d(k-i)}{ik}w.
$$
Entries outside the triangle vanish. This equality is obtained by dividing the $Q$ recurrence by $w^d$. The equality $a_i=1$ makes $w$ common to all stages.

At the start of the infinite terminal stage, $d$ previous deaths leave $k-d$ particles following the last birth. Each particle now contributes a factor $w$ because its remaining lifetime is an independent rate-one exponential and its cost rate is $1/k$. The no-death contribution through the first $k-1$ stages is $p_0 w^{k-1}$, with $p_0=(k-1)!/k^{k-1}$. Hence the **exact square identity** is
$$
 \Phi(u)=p_0 w^{2k-1}\sum_{d=0}^{k-1}P_{k-1,d}.
$$
This uses the predecessor's infinite-final-horizon identity, including the separately treated $m=k,i=j=k$ corner of Wästlund's recurrence. No division by the zero final horizon rate occurs.

## A zero-free region at the boundary pole

Every square satisfies
$$
 |u|<1,\quad |1-u|\le\frac1{3k(k-1)}
 \quad\Longrightarrow\quad \Phi(u)\ne0.
$$
Indeed $\Re w>1/2$. The constant term of $x_{i,d}$ is nonnegative, so $|x_{i,d}|\ge d(k-i)|w|/(ik)\ge |w|/[k(k-1)]\ge3$. Induct on $i$, then $d$, and use $(i-d+1)/k\le1$ to obtain
$$
 |P_{i,d}|\le(2^{-d}+2^{-(d-1)})/3=2^{-d}.
$$
The term $P_{k-1,0}=1$ dominates the other terms since the geometric sum ends at $k-1$. This is a region next to the first pole for every square size, including the endpoint inaccessible to the final finite-horizon normalization. Most of the balanced disk remains open.

The same formula shows that the normalized pole coefficient is precisely $p_0$ as $u$ approaches 1 from within the disk. Each positive-$d$ term goes to zero successively by the triangular recurrence. W08 had an earlier endpoint numerator evaluation, so this observation makes no priority claim for that coefficient.
