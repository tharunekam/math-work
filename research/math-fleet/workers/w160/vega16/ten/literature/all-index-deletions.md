# Exact support count across every complete Vega index

For **exactly 65,314 of the 65,535 nonempty supports** of the registered 16-vertex graph, there exists a complete Vega graph $U_i$ such that the support maps homomorphically to $U_i-x$ for every choice of its deleted vertex $x$. The 119 ten-representative maps and eighteen further support families give the positive direction at indices three or four. The argument below proves that increasing the index adds no cases. [Explicit positive maps](./original-support-deletions.md)

## A finite target for one deletion type

Let a graph on at most $n$ vertices have a homomorphism into $U_i-a$, where $a$ is the first exterior vertex of its six-cycle. Write each core vertex as a class and an offset. The three consecutive classes $A,B,C$ have lengths $i,i,i-1$, respectively, and offsets start at zero. Within a class there are no edges. Direct substitution into the core's circular-distance definition gives the following rules.

| Classes | Edge condition |
| --- | --- |
| $A(r),B(s)$ | $r\le s$ |
| $B(s),C(t)$ | $s\le t$ |
| $A(r),C(t)$ | $t<r$ |

Sort the distinct offsets that occur anywhere in the image of the homomorphism and replace each by its zero-based rank. There are at most $n$ such offsets, so each rank is at most $n-1$. Preserve the class and each exterior vertex's name. Every rank lies in every core class of $U_{n+1}$, including its shortest class of length $n$. The comparisons in the table, and hence all core edges, are preserved. Exterior adjacencies depend only on the core class and the exterior name. The compressed map therefore takes values in $U_{n+1}-a$. For graphs on at most sixteen vertices, a single target $U_{17}-a$ suffices to test all possible indices.

## Applying the finite test

The [three-colorability calculation](./deletion-chromatic-barrier.md) eliminates 213 four-chromatic supports for all indices. For each of the other eight residual supports the verifier exhaustively tests homomorphisms into $U_{17}-a$. Each target assignment restricts the allowed images of adjacent source vertices. The search discards an image only when its neighbor has no compatible value. If all choices fail it backtracks, and it considers every remaining choice of each successive source vertex. Every search terminated with an empty solution set after 1,252–1,283 recursive states. The source and all eight raw counts accompany this note. Run `node verify-all-index-deletions.mjs`.

All 221 residual supports therefore fail to map to this one deletion type for every index. On the 25,600 supports satisfying the four necessary positive-pair tests, the corresponding exact count is 25,379. This characterizes the scope of deleting an unspecified vertex and proving transfer by a homomorphism for **every** possible choice. Further vertex-specific results in the literature may have broader consequences for the original sparse-half question.
