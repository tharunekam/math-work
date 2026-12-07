# A full-dimensional physical collar of the triply tied extremal face

Normalize a weighting in the original pole chamber C298 to total mass one. Let $I=N(15)$ be its maximum independent set, of mass $A$, and write $R=1/2-A$. Define $J=N(10)$ and $K=N(13)$. Put
$$
e_1=A-w(J),\qquad e_2=A-w(K),\qquad \delta=R-1/10.
$$
These three quantities are nonnegative on the chamber. If
$$
\max(\delta,e_1,e_2)\le \varepsilon=\frac1{35000},
$$
the physical sparse-half minimum is at most $1/50$, with equality exactly for a complete balanced pentagon on the positive support. This chamber portion has full dimension. For example, perturb any one of the original 26 sharp mass-one generators toward the average of all normalized primitive generators. The average belongs to the relative interior of the full-dimensional chamber, so sufficiently short such perturbations have neighborhoods inside the three strict upper guards.

Write $X=\{9,11,14\}$, $Y=\{13\}$, $Z=\{6,7\}$, $T=\{8,12,15\}$ and let $H$ consist of the other seven vertices. Then $I=X\cup Y$, $J=X\cup Z$, and $K=Z\cup T$. Write $x=w(X)$ and $y=w(Y)$, so $x+y=A$. Direct subtraction gives
$$
w(Z)=y-e_1,\qquad w(T)=x+e_1-e_2,\qquad w(H)=2R+e_2.
$$
The set $Y$ is complete to $Z$ and $T$ and anticomplete to $H$. The physical graph on $H$ is bipartite with sides $\{0,1,2\}$ and $\{3,4,5\}$ and isolated vertex 10. The failed-fill rows of C298 give mass at most $R$ to each of those two sides before the isolate is added. The ineligible group price gives $y\ge2/5-2R$, whence $x\le1/5+\varepsilon$.

The proof assumes $\beta\ge1/50$ and recovers a thick complete pentagon. An independent $H$-set of mass at least $R+e_2/2$ exists by bipartiteness. It can be joined to $Y$, so maximality of $I$ gives $x\ge R+e_2/2$. Start with $J$ and fill from $T$ up to the required $R+e_1$. Any remaining shortage is at most $e_2/2$, since $w(T)=x+e_1-e_2$. Arbitrary additional filling costs at most $1/2$ per unit of mass. Selection from $T$ sees only $X$ in $J$. It follows that
$$
\beta\le (R+e_1)x+e_2/2.
$$
Since $(1/5-9\varepsilon)(1/10+2\varepsilon)\le1/50-\varepsilon/2$, one has $x\ge1/5-9\varepsilon$. In particular $w(T)\ge R+e_1$; the entire $J$-fill can now be taken from $T$ alone. Also $y\le1/5+9\varepsilon$.

Because the entire $J$-fill is feasible, the lower bound $1/50\le\beta$ also gives $x\ge 1/(50(R+e_1))\ge1/5-2(\delta+e_1)$. The last inequality follows by multiplying by $1/10+\delta+e_1$. Consequently $x\ge1/5-4\varepsilon$ and $w(Z)=1/2-R-x-e_1\le1/5+2\varepsilon$. Also $w(T)\le1/5+2\varepsilon$.

Let $M_{XT}$ and $M_{XH}$ be the total weighted nonedge mass across these pairs of physical sets. Fill $J$ by taking the same proportion $(R+e_1)/w(T)$ of every vertex in $T$. Its cost is $(R+e_1)x-(R+e_1)M_{XT}/w(T)$. For $H$, take either bipartition side in its entirety and fill to $R$ from isolated vertex 10, then add $I$. Vertex 10 sees all of $X$, so these two sparse-half deficits from the benchmark $Rx$ sum to precisely $M_{XH}$. The standing assumption yields
$$
M_{XT}\le \frac{1/5+2\varepsilon}{1/10} \big((1/10+2\varepsilon)(1/5+\varepsilon)-1/50\big),\qquad
M_{XH}\le2\big((1/10+\varepsilon)(1/5+\varepsilon)-1/50\big).
$$

Put $b=1/175$ and use subscript $b$ to denote sites of mass at least $b$. If $X_b,T_b$ miss an edge, choose the $J$-fill to include at least $b$ of its designated $T$ vertex. If $X_b,H_b$ miss an edge, choose the independent $H$-fill using the side containing the designated $H$ vertex. In either case the saving is at least $b^2$, and the resulting cost is bounded above by $(1/10+2\varepsilon)(1/5+\varepsilon)-b^2<1/50$. Thus both heavy pairs are completely joined.

Choose a physical vertex of $X$ at random with probability proportional to its mass. Its expected missed mass of $T$ plus one twentieth of its missed mass of $H$ is $(M_{XT}+M_{XH}/20)/x$. The displayed bounds and $x\ge1/5-4\varepsilon$ put this average below $(26/5)\varepsilon$. Hence some positive pivot misses at most $(26/5)\varepsilon$ of $T$ and at most $104\varepsilon$ of $H$. Let $T_*$ and $H_*$ be its actual neighbors in the two sets. Triangle-freeness makes $H_*$ independent and anticomplete to $T_*$. Since $104\varepsilon<b$, every heavy $H$ vertex lies in $H_*$. Vertex 10 also lies there regardless of its mass.

If $H_b,Z_b$ miss an edge, start with $K$ and fill $R+e_2$ from $H_*$, including at least $b$ of the designated $H$ vertex. This is possible since $w(H_*)\ge2R+e_2-104\varepsilon\ge R+e_2$. The entire fill sees at most $(26/5)\varepsilon$ of $T$ and saves at least $b^2$ against complete adjacency to $Z$. Its cost is at most
$$
(1/10+2\varepsilon)(1/5+2\varepsilon+(26/5)\varepsilon)-b^2<1/50.
$$
Thus the last heavy pair must also be complete.

The five independent classes in cyclic order are $X_b,T_b,Y,Z_b,H_b\cup\{10\}$. Every neighboring pair is completely joined and the nonneighbors are anticomplete. In particular $T_b,H_b\cup\{10\}$ have a common neighbor in $X_b$, which has positive mass. Vertex 10 is itself complete to $X$ and $Z$, and is anticomplete to $T$, $Y$, and the other six sites of $H$. The five class masses are at least
$$
1/5-4\varepsilon-3b,\quad 1/5-5\varepsilon-3b,\quad 1/5-2\varepsilon,\quad
1/5-3\varepsilon-2b,\quad 1/5-6b.
$$
The last, and smallest, bound is $29/175>19/115$. The degree-free thick-core theorem at commit **ab193554dc168e53c14ac59281f02310ee8cff73** supplies the desired inequality and equality criterion with arbitrary outside vertices.
