# The weighted nine-colour template

Let $T_{ijk}$ be the symmetric zero–one array defined by `edge` in the original nine-colour source tree `9300240273a68156b67ebfd3fc203c5ff4ee9035`. Define $T(x,y,z)=\sum_{ijk}T_{ijk}x_i y_j z_k$ and $P(x)=T(x,x,x)$. The simplex consists of nine nonnegative coordinates with sum one.

## Finite identities

The three disjoint groups are $G_0=038$, $G_1=147$, and $G_2=256$. A string such as $038$ denotes the set $\{0,3,8\}$. For every fixed vertex $i$ and every ordered pair of groups $G_t,G_u$, exactly five of the nine pairs $(j,k)\in G_t\times G_u$ satisfy $T_{ijk}=1$. Every ordered triple of groups contains fifteen accepted ordered triples.

For each $t$, let $\mathcal P_t$ be the partition in the corresponding row.

| Group | Blocks of the partition |
| --- | --- |
| 038 | 012, 345, 678 |
| 147 | 016, 234, 578 |
| 256 | 067, 123, 458 |

For every $i,j$, the sum $\sum_{k\in G_t}T_{ijk}$ is one when $i,j$ lie in the same block of $\mathcal P_t$, and two otherwise. The independent program `verify-nine-colour-blocks.js` checks all 81 rooted counts, 27 group-triple counts and 243 partition entries. It also returns explicit tetrahedra for all 36 pair identifications and all 75 possible additions of an omitted nonmonochromatic triple.

## Equality on a two-dimensional simplex

If every member of $G_t$ receives weight $a_t$, then $P(x)=15(a_0+a_1+a_2)^3$. The simplex constraint gives $P(x)=5/9$, including on the boundary. The rooted counts also give $T(x,x,e_i)=5(a_0+a_1+a_2)^2$ at every such point and every $i$.

## Reduction to 27 six-colour faces

Suppose $x$ in the simplex satisfies $P(x)>5/9$. Choose a group $G_t$ whose three coordinates are positive. Let $b=\mathbf 1_{G_t}/3$, $v=x-b$, and $A=\sum_{D\in\mathcal P_t}(\sum_{i\in D}v_i)^2$.

The rooted identities imply $P(b)=5/9$ and $T(b,b,v)=(5/9)\sum_i v_i=0$. The partition identity gives

$$
3T(b,v,v)=2(\sum_i v_i)^2-\sum_{D\in\mathcal P_t}(\sum_{i\in D}v_i)^2=-A.
$$

Expanding the cubic gives

$$
P(b+sv)=5/9+s^2(sP(v)-A).
$$

Since $P(x)>5/9$, we have $P(v)>A\ge0$. Consequently $P(b+sv)>P(x)$ for every $s>1$. At least one member $i$ of $G_t$ has $x_i<1/3$, since the alternative forces $x=b$. Choose the first exit time

$$
s=\min_{i\in G_t,\,x_i<1/3}\frac{1/3}{1/3-x_i}>1.
$$

The resulting vector stays nonnegative and normalized, preserves all previous zeros and gains at least one new zero in $G_t$. Repeat for each group still entirely positive. After at most three steps the support has at most two members in each group. It lies in one of the 27 faces obtained by removing one member of every group. Thus any bound $P\le5/9$ on those six-colour restrictions gives the same bound on the complete nine-colour template. Every restriction remains tetrahedron-free. The uniform point realizes equality.

The finite program `bind-nine-faces.py` binds the published six-colour catalogue digest and checks all 27 restrictions on their 50 unordered nonmonochromatic words. They have nine isomorphism types. The file `nine-colour-faces.json` gives an individual source-to-catalogue colour permutation for every face and covers all of them with eight distinct maximal catalogue masks. Their zero-based data-row indices are 352, 2324, 2425, 7174, 13035, 13046, 13107 and 13699. Their individual cubic upper bounds suffice for this transfer.

## Strict local bound transverse to the equality plane

Write $x=b+v$, where $b_i=a_t$ in $G_t$ and $a_t$ is the average weight of $x$ on $G_t$. Then $\sum_{i\in G_t}v_i=0$. The same identities yield

$$
P(x)=5/9-3\sum_t a_t\sum_{D\in\mathcal P_t}(\sum_{i\in D}v_i)^2+P(v).
$$

Let $S(v)=\sum_{t,D}(\sum_{i\in D}v_i)^2$. Write $v$ in the ordered basis obtained in each displayed group $G=(p,q,r)$ from $e_p-e_r,e_q-e_r$. The six consecutive leading principal minors of the integer matrix for $2S(v)-\lVert v\rVert_2^2$ are $10,75,390,1521,3978,7803$. Sylvester's criterion gives $S(v)\ge\lVert v\rVert_2^2/2$. Since $|P(v)|\le\lVert v\rVert_1^3\le27\lVert v\rVert_2^3$, all positive deviations satisfying $0<\lVert v\rVert_2<\min_t(a_t)/18$ have $P(x)<5/9$.

The transfer uses the independent bound on the six-colour restrictions. The exhaustive finite identities and the transverse estimate hold on their own.
