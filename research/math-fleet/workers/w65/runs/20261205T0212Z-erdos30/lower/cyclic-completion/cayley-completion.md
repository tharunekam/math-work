# A short candidate list and unique decoding for dense cyclic Sidon cores

Let $G$ be a finite abelian group of order $v$. Let $A\subset G$ have $k$ marks and injective nonzero directed differences. Write $H$ for the group elements other than zero missing from $A-A$, so $\delta=|H|=v-1-k(k-1)$. These statements concern completion in the **same ambient group**.

## Candidate bound allowing repairs

Fix a nonnegative deletion budget $s$, and put $d=k-4s$. An outsider $x\notin A$ is called repairable if $(A\setminus T)\cup\{x\}$ is Sidon for some $T\subset A$ with $|T|\le s$. If $d>0$ and $d^2>\delta$, the total number of repairable outsiders is at most

$$
\frac{\delta(d-1)}{d^2-\delta}.\tag{1}
$$

In fact the same upper bound holds for the explicitly computable, possibly larger list

$$
L_s(A)=\{x\notin A: |(x-A)\cap H|\ge d\}.
$$

**Proof.** For $x\notin A$, there are exactly

$$
k-|(x-A)\cap H|
$$

ordered triples $(b,c,a)\in A^3$ with $b+c-a=x$: each choice of $b$ gives the nonzero difference $x-b$, which has exactly one ordered representation $c-a$ if it is present. Each surviving triple obstructs insertion because $x+a=b+c$ is a nontrivial equality of unordered pairs. A fixed old mark can cover at most one triple as $b$, one as $c$, and two as $a$: when $a$ is fixed, $b+c=x+a$ determines at most one unordered pair. Therefore deleting $s$ old marks destroys at most $4s$ ordered triples.

For different outsiders $x,y$, the translates $x-A,y-A$ have at most one common point, since two common points would give two representations of $x-y$. If $e=|L_s(A)|>0$, trim each corresponding subset of $H$ to exactly $d$ elements. Let $n_z$ mark how many of these subsets contain $z\in H$. Then $\sum_z n_z=ed$ and $\sum_z n_z(n_z-1)\le e(e-1)$. Cauchy–Schwarz gives $e^2d^2\le\delta(ed+e(e-1))$, which rearranges to (1). If $\delta=0$ the list is empty for $d>0$.

At the incidence modulus $v=K(K-1)+1$, writing $k=K-t$ gives $\delta=t(2K-t-1)$. Hence if $1\le t=o(K)$ and $s=o(K)$, at most $(2+o(1))t$ outsider marks are candidates, even when different outsiders may use different repairs. No projective-plane or prime-power assumption enters this bound.

## An exact completion decision with fewer than a quarter of the marks erased

A perfect difference set $D$ of size $K$ contains each nonzero directed difference exactly once. Given a Sidon core $A$ with $K-t$ marks at the incidence modulus, compute

$$
E(A)=\{x\notin A:x-A\subseteq H\}.
$$

If $4t<K$, a perfect completion exists **if and only if** $A\cup E(A)$ has size $K$ and is Sidon. If it exists, it is unique.

To prove this, assume some perfect completion $D$ exists. For $x\in D\setminus A$ no triple from $A$ can sum as $b+c-a=x$, because that would be a nontrivial Sidon collision within $D$. Hence $x\in E(A)$. For $x\notin D$ there are exactly $K$ such ordered triples in $D$, and removing the $t$ old marks destroys at most $4t<K$ of them. Such an $x$ cannot lie in $E(A)$. This proves $A\cup E(A)=D$. Conversely, a $K$-point Sidon subset of the incidence modulus represents all $K(K-1)=v-1$ nonzero differences and is therefore perfect. No promise of an existing completion is needed to run the decision test.

In particular, two distinct perfect difference sets **as subsets of this fixed group** can never share more than $K-\lceil K/4\rceil$ marks. The setwise assertion includes translates and dilates; repeated descriptions of an identical subset are immaterial.

For a concrete infinite family with non-prime-power core cardinality, take $q=4^m$, $m\ge2$. Singer gives a cyclic perfect difference set with $K=q+1$ at modulus $q^2+q+1$. Removing any two marks yields a core of cardinality $q-1=(2^m-1)(2^m+1)$, a product of coprime odd factors both exceeding one. The completion decision restores precisely the two erased positions. Thus replacing a few marks of these cores cannot produce a new perfect design at the same modulus. [Singer's construction](https://doi.org/10.1090/S0002-9947-1938-1501951-4)

Candidate enumeration can use a bit array for the present directed differences, followed by scanning each outsider against the core until a blocker is found. Filling the difference table takes $O(k^2)$ group operations, the straightforward list scan takes $O(vk)$, and verifying a proposed completion costs $O(K^2)$. Resolving Erdős 30's uniform lower estimate still requires ordinary integer rulers, or modular constructions with suitable diameters across the cardinality gaps. This fixed-modulus decoder by itself supplies neither.
