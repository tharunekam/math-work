# Total edge distance for matching templates

Fix nonnegative integers $a,b,c$, an integer $h\ge2$, and a lower bound $K$. An arbitrarily large even $k\ge K$ has the following property. Take any valid order in the square-root band

$$
(k+c+1)^2\le n<(k+c+3)^2,\quad (k+1-a)q\le n\le(q+b)^2,\quad k\le t\le q.
$$

Choose any abelian group of order $q$, row endomorphisms $T_i$, column labels $L_j$ and offsets $r_i,s_j$. In every cell of a directed class relation of minimum outdegree at least $k$, prescribe the matching $x+y=T_i(L_j)+r_i+s_j$. Inject the $tq$ positions into a simple quadrilateral-free graph on $n$ vertices. Let $M_i$ count the prescribed directed edges from row $i$ missing from the graph. Set $C=a+2c+5$.

At most $t/h$ rows satisfy $hM_i+Cq<(h-1)kq$. The total consequently satisfies

$$
h^2\sum_i M_i+htCq\ \ge\ (h-1)^2tkq.
$$

For $q=k+1$, the canonical placement occupies all $q^2$ vertices. The complete off-diagonal template prescribes $q^2(q-1)$ directed edges when summed over the rows, counted with their origins. For these orders its missing directed-edge fraction is at least $(1-1/h)^2-5/(hk)$. Choosing $h$ and then $K$ makes this fraction arbitrarily close to one, uniformly over the group, the labels, the maps and the graph.

For the row count, isolate rows violating the claimed lower loss bound. Among sufficiently many exceptional rows, $2h$ share a prime-torsion tag. Each would retain more than $(k+C)q/h$ directed edges. The pairwise-intersection bound from the finite-group construction forces those $2h$ rows to retain at most $2(k+C)q$ in total. Bounding the number of exceptional rows and then summing the losses gives the two inequalities.

The 62 preceding modules and their source manifest are in the sibling directory `edge-distance`. The independent fresh-import receipt records the compiler, every declaration and its axioms. With Lean 4.33.1 on the executable path, run `python3 reproduce.py` from this directory. It compiles the required source closure in an empty directory and freshly imports the seven named declarations.
