# Minimum number of optimal residue assignments at a specified deficit

Fix a finite set $U$ partitioned separately by $k$ row labels. Classes of distinct rows meet in at most one site. For residue classes modulo primes $p,q$, this holds whenever the interval has at most $pq$ integer sites. Choose one class per row. Suppose the least number left uncovered is $r\ge1$, and at least one minimizing assignment has exactly one private site per row. Write $s=\binom{k+1}{2}-(|U|-r)$ for the exposure deficit. Let $M(k,r,s)$ be the least possible **total** number of minimizing assignments among such finite systems.

Let $D_r(h)$ count injections from $h$ labels into $r+h$ sites with one distinct forbidden site for each label. In particular $D_r(0)=1$, $D_r(1)=r$, and $D_r(2)=r^2+r+1$. For a graph $G$ write $c_h(G)$ for its number of $h$-vertex cliques, including one empty clique.

**Theorem.** For every $0\le s\le\binom{k}{2}$,
$$
M(k,r,s)=\min_{\substack{|V(G)|=k\\ |E(G)|=s}}\sum_{h=0}^{k}c_h(G)D_r(h).
$$

## From an optimum to a graph

Fix a minimizing assignment as in the hypothesis. A pair of rows can be freed together with only two extra survivors unless a site is owned by exactly those two rows. Write $t$ for the number of sites owned by at least three rows. The graph consisting of clean pairs has $s+t$ edges. Indeed missing pairs contribute one each and a site of multiplicity $d\ge3$ contributes $\binom d2$ distinct clean pairs, whereas the deficit charges it $\binom d2-1$. This is where the one-point intersection condition enters.

From each of the $t$ larger owner sets delete one chosen pair. These pairs are distinct. The resulting graph $G$ has $s$ edges. No clique of $G$ contains a full owner set of size at least two, so freeing a clique $H$ uncovers only its $h=|H|$ distinct private sites in addition to the $r$ original survivors. Each freed row is injective on this residual set. If it could hit two residual sites in one class, the other $h-1$ rows could hit distinct further sites, contradicting optimality. Selecting $h$ distinct sites therefore yields an optimal completion, and selecting a different site in each row changes all $h$ coordinates. The number with exactly that support is $D_r(h)$. Distinct supports give disjoint completions. This proves the stated lower bound for the fixed assignment.

## Exact construction

Given any simple graph $G$ on $k$ labeled vertices with $s$ edges, place a private site at each vertex, a joint site for every nonedge, and $r$ isolated sites. The designated class of row $i$ contains its private site and all joint sites incident to $i$. Each other point constitutes its own singleton class in that row. This yields the required pairwise intersection property. The designated tuple leaves exactly $r$ sites.

Omitting the designated classes in a set $H$ of $h$ rows exposes $r+h$ sites plus the number of nonedges induced by $H$. Each alternative class in the omitted rows is a singleton. Hence the optimum is exactly $r$, and a tuple attaining it can omit a set of designated choices only when that set is a clique. Then every injection from the omitted labels into the $r+h$ remaining sites that avoids their own private sites gives a different optimum. This attains the displayed clique polynomial for each graph individually, including the case where some designated classes are singletons.

Every finite partition system in this construction can be represented on integer marks by distinct prime labels. At each row use a prime larger than the number of sites, assign its classes different residues, and use CRT separately for the positions of the marks. That direct representation imposes no short span. The small explicit tables below separately achieve a span smaller than every pair product. The sharp minimum concerns a fixed residual set after all other rows have been held fixed. For a globally optimizing primorial interval the lower bound applies to the actual residual fiber whenever its hypotheses are met.

## Exact evaluations

For $s\le\lfloor k^2/4\rfloor$ choose a bipartite graph with $s$ edges. No choice of graph can lower its empty, one- and two-vertex clique counts, giving
$$
M(k,r,s)=1+kr+s(r^2+r+1).
$$
For $s=\lfloor k^2/4\rfloor+q$ with $1\le q<k/2$, the Erdős–Rademacher theorem and the Lovász–Simonovits refinement give at least $q\lfloor k/2\rfloor$ triangles. Start with a balanced complete bipartite graph and add a star of $q$ edges inside its larger class. Each new edge has exactly $\lfloor k/2\rfloor$ triangles and no four-clique is created. Thus
$$
M(k,r,s)=1+kr+sD_r(2)+q\lfloor k/2\rfloor D_r(3).
$$
The triangle estimate is due to Lovász and Simonovits, *On the number of complete subgraphs of a graph* (1976). [Author-hosted sequel and theorem statement](https://www.renyi.hu/~miki/LovSimBirk.pdf).

An exact answer holds for every integral clique-density construction. Take $d\ge2$, integers $u\ge v\ge1$, $k=(d-1)u+v$, and
$$
s=\binom{d-1}{2}u^2+(d-1)uv.
$$
The complete $d$-partite graph with $d-1$ parts of size $u$ and a remaining part of size $v$ minimizes every clique count simultaneously for that edge count. For clique order at least three this is Christian Reiher's clique density theorem with density $s/k^2$ in his normalization. The first three terms of the clique polynomial already depend only on $k,s$. With the second term omitted at $h=0$,
$$
M(k,r,s)=\sum_{h=0}^{d}D_r(h)\left[\binom{d-1}{h}u^h+\binom{d-1}{h-1}u^{h-1}v\right].
$$
[Christian Reiher, *The clique density theorem*, Annals of Mathematics 184 (2016), 683–707](https://doi.org/10.4007/annals.2016.184.3.1).

## Asymptotic minimum

Let $2s_k/k^2\to\delta$ strictly between $1-1/(d-1)$ and $1-1/d$ for fixed $d\ge2$. Define $c>b>0$ by $(d-1)c+b=1$ and $1-(d-1)c^2-b^2=\delta$. Then
$$
M(k,r,s_k)=(c^{d-1}b+o(1))D_r(d)k^d
$$
uniformly in positive integers $r$, including $r$ varying with $k$. Reiher's bound gives the requisite number of $d$-cliques. At $d=2$ this is the edge count. For an upper bound choose real part proportions for the actual density and round to integers preserving $k$. If necessary move a bounded number of vertices from a larger part to the smaller part so the complete multipartite graph has at least $s_k$ edges. Each such transfer adds order $k$ edges since the limiting part proportions differ. Delete its $O(k)$ excess edges. At most $O_d(k^{d-1})$ cliques of size $d$ are lost and no larger clique appears. Lower-order terms are $O_d(D_r(d)k^{d-1})$, uniformly since each allowed $(h-1)$-injection extends in at least $r$ ways when a new row and a new site are added. The density limit here is strictly inside one interval between successive Turán densities.

## Verification

The graph census examines every labeled graph through seven vertices for residual counts 1, 2, and 3. It compares every applicable minimum with the first two finite-range formulas. The independent arithmetic comparison makes each ordinary pair site and private site into an explicit integer of the appropriate residue and compares direct class-union enumeration to the predicted clique sum. In 3,324 cases it represents 1,269,185,118 class assignments. It prunes only when the sum of remaining row capacities cannot attain the target. The general formula and the analytic corollary are paper deductions; the numerical checks establish the stated finite comparisons.
