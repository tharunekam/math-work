# Finite fields and cyclic rings in the scheduled order bands

Fix nonnegative integers $a,b,c$. The scheduled band for even degree $k$ consists of the orders $(k+c+1)^2\le n<(k+c+3)^2$. A construction using a field or ring of size $q$ in the widened range requires $(k+1-a)q\le n\le(q+b)^2$.

For every threshold $K$ there is an even $k\ge K$ such that this entire band misses the widened range for every prime power $q$. To see the arithmetic, any usable $q$ satisfies $k+c+1\le q+b$ and $q\le k+a+2c+5$ for sufficiently large $k$. The proof chooses a run of consecutive integers in which each integer has two coprime nontrivial factors. It places the entire interval of candidate field sizes inside that run. The kernel theorem is `Ramsey552.ProjectiveFieldBarrier.uncovered`.

For a fixed $q$ and $k\ge2$, the projective extension from $q^2$ to $q^2+q+1$ intersects a scheduled band exactly when the original field interval intersects it. Indeed, from a projective order $n$ in the band, $m=\min(n,q^2)$ belongs to the same band and satisfies $(k+1)q\le m\le q^2$. This concerns the existence of an intersection. The extension can realize additional individual orders inside that band.

The corresponding complete affine lift over the cyclic ring $\mathbb Z/q\mathbb Z$ has a vertex $(i,x)$ for every class $i$ and fiber coordinate $x$. Above each retained class edge $ij$ it uses the matching $x+y=L_iL_j\pmod q$. Suppose $q=rs$, there are $t>r$ classes, and $2k>t+s$ where every class has at least $k$ neighbors. Two classes have equal labels modulo $r$. These two classes have more than $s$ common neighbor classes, so two of the common classes have equal labels modulo $s$. The product of the two label differences vanishes modulo $q$. The proof constructs two distinct common neighbors in the lift using explicit fiber coordinates. In a simple graph these four vertices give a quadrilateral. This argument allows arbitrary labels and arbitrary class edges subject to the minimum degree bound.

Combining the two arguments, for arbitrarily large even degrees every complete cyclic-ring lift with $k\le t\le q$ in that widened range has a quadrilateral at the level of the full lift. This constrains the construction used to search for witnesses to Erdős 552(ii). The existence of other graphs at those orders remains open. Proofs of nine declarations, the original four-module build log, source digests and a fresh import audit are recorded in `field-and-ring-kernel.json`.

Run `python3 check_field_barriers.py --lean /path/to/lean --receipt verified.json` with Lean 4.33.1.
