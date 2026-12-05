# Finite bounds for complete multipartite Fon-der-Flaass orientations

Use the complementary hypergraph convention. In an orientation of a complete multipartite graph, admit a triple when its vertices do not all lie in one part and no vertex sends arcs to both other vertices. Assume no alternating directed four-cycle between any pair of parts. The family under consideration may be any subfamily of these ordinary three-vertex edges. The asymptotic five-ninths statement for this class is Razborov's complete-multipartite case, expressed for the complement. [Razborov, 2011, Theorem 2.3(a)](https://arxiv.org/abs/1008.4707)

## Integer formulation

Let the part sizes be $b_j$, the vertex outdegrees be $d_i$, and the order be $n$. Every admitted ordinary edge supplies six ordered words of distinct vertices. Each oriented arc $i\to j$ supplies three further words with the vertex $i$ doubled. These words are pairwise disjoint. The number of all admitted words is $n^3-\sum_j b_j^3-3\sum_i d_i^2$. Thus
$$
6e+3\sum_i d_i(d_i+1)+\sum_j b_j^3\le n^3,
\qquad
2\sum_i d_i+\sum_j b_j^2=n^2 .
$$
Equality in the first relation holds for the full admitted family.

Write $Q=\lceil n/3\rceil$ and $t=3Q-n\in\{0,1,2\}$. Put $E=\sum_i(d_i-Q)(d_i-Q+1)$ and $F(x)=x(Q-x)(2Q-x)$. Each vertex term in $E$ is nonnegative because its two factors are consecutive integers. Substituting the pair identity in the first inequality gives
$$
 6e+3E+\sum_j F(b_j)\le n^3-3Qn^2+(5Q^2-3Q)n .
$$
It is sufficient to prove $3E+\sum F(b_j)\ge t(Q^2-1)$.

## Two large parts

Suppose parts of sizes $Q+A$ and $Q+B$ satisfy $A+B\ge0$. This includes cases in which one of $A,B$ is negative. Set $T=A+B+t$. Their complement has $Q-T$ vertices. The orientation induced on their union is acyclic. Indeed, a shortest directed cycle in a bipartite tournament is a directed four-cycle, excluded by the hypothesis. List the vertices of that union in reverse topological order. At its position $j$, counting from zero, a vertex has outdegree at most $Q-T+j$. The first $T$ vertices contribute at least
$$
 \sum_{s=1}^T s(s-1)=(T^3-T)/3
$$
to $E$. To merge two remaining parts of sizes $x,y$, use $F(x)+F(y)-F(x+y)=3xy(2Q-x-y)\ge0$. Their total is at most $Q$, so all remaining parts together cost at least $F(Q-T)$. Expansion now gives
$$
 3E+\sum_jF(b_j)-t(Q^2-1)\ge(A^3-A)+(B^3-B)\ge0 .
$$
The last inequality uses that $u^3-u$ is odd and nondecreasing on integers and that $A\ge-B$.

## Remaining part sizes

If every $b_j<Q$, then $F(b_j)\ge(Q+1)b_j$. Summing beats the required target because the difference is $(3-t)Q(Q+1)>0$.

Otherwise there is exactly one large part $Q+A$, with $A\ge0$, and each other part is at most $Q-A-1$. Consequently its cost per vertex is at least $(A+1)(Q+A+1)$. The total cost less the target is bounded below by
$$
 Q(Q+A+1)(A+2-t)-(2+t)A^2-(1+2t)A .
$$
This is bounded below by $A[Q(Q+A+1)-4A-5]$, since the difference is $(2-t)[Q(Q+A+1)+A^2+2A]\ge0$. For $A=0$ this suffices. For $A>0$, one may include a dummy empty part. The no-large-pair hypothesis gives $A\le Q-1$. If $Q\le2$, the other parts would all be empty and total size $3Q-t$ would force a contradiction. Thus $Q\ge3$, and $Q(Q+A+1)\ge3(Q+A+1)\ge4A+5$.

## Attainment

Use a directed three-cycle of parts, with $t$ parts of size $Q-1$ and the remaining parts of size $Q$. All outdegrees are $Q-1$ or $Q$, all vertices contribute zero to $E$, and the total block cost is exactly $t(Q^2-1)$. Filling the entire admitted ordinary family makes every word count exact. Hence the proposed extremal number in this class is
$$
 \frac{n^3-3Qn^2+(5Q^2-3Q)n-t(Q^2-1)}6 .
$$
At $n=3q$ it is $(5q^3-3q^2)/2$.

## Verification state

The finite bound $54e+9n^2\le5n^3+27n$, the normalized binomial-density estimate, and the limiting upper bound $5/9$ have passed original-source Lean 4.33.1 checks and independent standard-axiom reimports. The exact all-order integer formula above has been derived and implemented in candidate Lean modules. Its full kernel verdict is pending. Independent exhaustive enumeration at orders 1 through 7 checks the word identity and integer charge on every eligible orientation of each partition shape. These are results about the stated representable class. The unrestricted catalogue problem remains open.
