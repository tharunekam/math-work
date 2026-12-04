# Seven diameter pairs suffice for the one-spare-distance rigidity theorem

If the diameter graph consists of a matching of size $k\ge7$ and isolated sites, and the $2k$ endpoints have at most $k+1$ positive distances, then every matched diameter has the same midpoint. Thus a matching with two different midpoints and $k\ge7$ forces at least $k+2$ endpoint distances. Under the same small-palette hypothesis the endpoints lie among the vertices of a regular $2k$-gon or $2k+2$-gon. Additional sites need not lie on that grid.

The [companion proof](near_saturation.md) handles all $k\ge5$ when the endpoint palette has $k$ lengths or when each chord of step $k-1$ has its larger possible rank. For clarity, in the latter branch the constant-side cases are regular $2k$-gons, while the alternating-side case contradicts the palette budget. The following replaces the other branch of that argument for every $k\ge7$.

Use its notation for a rank-$k-1$ chord of step $k-1$: $p_0,\ldots,p_{k-1}$ are consecutive sites $v_0,\ldots,v_{k-1}$ of one rotation orbit on a circle of radius $R$. Its counterclockwise step angle $\theta$ lies in $(0,\pi)$. Put $C_t=|v_0-v_t|$. The first $k-1$ palette entries are $C_1<\cdots<C_{k-1}$. A step-$t$ chord with $1\le t\le k-2$ always has length either $C_t$ or $C_{t+1}$. Write $y_i=p_{i+k}$. For known anchors $v_j$, $0\le j\le k-1$, the distances from $y_i$ at $j\ge i+2$ agree with the distances from one of $v_{i+k},v_{i+k+1}$ to $v_j$. For $j\le i-2$ the candidates instead are $v_{i-k},v_{i-k-1}$. These alternatives follow by calculating the shorter boundary step between $p_j$ and $p_{i+k}$ as in the companion proof.

At $i=0$, there are $k-2\ge5$ eligible anchors in the first family. If $y_0$ differed from both candidates, its two perpendicular bisectors with them would meet the orbit circle in at most four points. Thus $y_0\in\{v_k,v_{k+1}\}$, making the diameter $D$ equal to $C_k$ or $C_{k+1}$. In either candidate family for any $i$, at least one candidate now has distance $D$ from $v_i$. If $y_i$ differs from that candidate, their bisector passes through $v_i$, leaving at most one further intersection with the orbit circle. If $y_i$ differs from both candidates, on that side at most three eligible anchors can satisfy the two distance alternatives. Thus four eligible anchors on a side force equality with a candidate. This applies on the right at $i=0,1$ and on the left at $i=k-2,k-1$ because $k\ge7$.

We will use the angle bound $\theta<2\pi/(2k-3)$. Indeed $C_{t+1}^2-C_t^2=4R^2\sin(\theta/2)\sin((t+1/2)\theta)$ is positive for $t=0,\ldots,k-2$. The arguments $(t+1/2)\theta$ start in $(0,\pi)$ and advance by less than $\pi$, so their sines cannot all remain positive beyond their first passage of $\pi$. This proves the bound.

If $C_k=C_{k+1}$, then $\cos(k\theta)=\cos((k+1)\theta)$, so $(2k+1)\theta$ is a multiple of $2\pi$. By the angle bound and $k\ge7$ this gives $\theta=2\pi/(2k+1)$. The site $y_1$ is one of $v_{k+1},v_{k+2}$. The former is at distance $D$ from both $v_0,v_1$, the latter from both $v_1,v_2$. This contradicts the diameter graph being a matching.

Hence $D=C_a$ for exactly one $a\in\{k,k+1\}$. The four forced virtual sites found above are
\[
 y_0=v_a,\qquad y_1=v_{a+1},\qquad
 y_{k-2}=v_{k-2-a},\qquad y_{k-1}=v_{k-1-a}.
\]
Indeed each must be at distance $D$ from the corresponding $v_i$. Together with the original arc they are $k+4$ distinct sites with known orbit indices. Their positive index differences include $1,\ldots,k+2$: for $a=k$ the indices are all consecutive from $-2$ to $k+1$; for $a=k+1$ the sites $v_{-3},v_{-2},v_0,\ldots,v_{k-1}$ already give differences $1,\ldots,k+2$. Thus the lengths $C_1,\ldots,C_{k+2}$ cannot all differ. Coincidence $C_s=C_t$ for $1\le s<t\le k+2$ forces an orbit of finite order $m$ dividing $t-s$ or $t+s$. In particular $k+4\le m\le2k+3$. Write $\theta=2\pi l/m$. The angle bound gives $0<l<m/(2k-3)\le(2k+3)/(2k-3)<2$, so $l=1$.

The $k+4$ known sites occupy more than half of this regular $m$-gon. Every grid difference is represented among them, by intersecting the known set with its translate. They already realize $D=C_a$, so this is the maximum chord of the whole grid. If $m$ is odd, this implies $m=2a+1$ or $2a-1$ since $0<a<m$. In the first case $v_0$ has distinct diameter neighbors $v_a,v_{a+1}$, and in the second case $v_a$ has distinct diameter neighbors $v_0,v_1$. All these sites are among the known endpoints, violating the matching hypothesis.

The remaining case is $m=2a$. Let $\epsilon=a-k\in\{0,1\}$. The known sites can be indexed by consecutive *hull* indices $j=-2,-1,0,\ldots,k-1,k,k+1$ as
\[
 p_j=v_j\ (0\le j<k),\qquad
 p_j=v_{j+\epsilon}\ (j=k,k+1),\qquad
 p_j=v_{j-\epsilon}\ (j=-2,-1).
\]
For $2\le i\le k-3$, fix the remaining unknown $y_i=p_{i+k}$. All but at most three of the $k+4$ known hull indices have boundary step $t\le k-2$ to $y_i$. The exceptions can only be $j=i-1,i,i+1$. For each eligible $j$ its distance to $y_i$ equals the distance to $p_j$ from one of just three fixed orbit sites
\[
                       v_{i+a-1},\quad v_{i+a},\quad v_{i+a+1}.
\]
Here is the complete index check, with the orbit indices reduced modulo $2a$. For $0\le j<k$ with $j\ge i+2$, the possible sites have indices $i+k,i+k+1$; with $j\le i-2$ the indices are $i-k,i-k-1$, congruent to $i+a+\epsilon,i+a+\epsilon-1$. For $j=k,k+1$, the distance step is $t=i+k-j$ and $p_j=v_{j+\epsilon}$, so adding $t$ or $t+1$ to $j+\epsilon$ yields $i+a,i+a+1$. For $j=-2,-1$, the distance step is $t=k+j-i$ and $p_j=v_{j-\epsilon}$, so subtracting $t$ or $t+1$ gives $i-a,i-a-1$, congruent to $i+a,i+a-1$.

If $y_i$ differed from all three fixed sites, the three bisectors could account for at most six eligible anchors. There are at least $k+1\ge8$. Hence $y_i$ is a grid site, and its distance $D=2R$ from $v_i$ makes it exactly $v_{i+a}$. This proves that all diameter segments are antipodal pairs on the same circle with the stated grid orders.
