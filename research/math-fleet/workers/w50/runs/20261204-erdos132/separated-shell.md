# Rare long distances in separated, locally connected planar configurations

Let P be a planar set of n points of diameter one. Suppose its minimum separation is at least c/√n for a fixed c>0. For some κ(c)>0 and all sufficiently large n, **every realized distance in [1−κ(c)n^(−1/3),1] occurs on at most n unordered pairs**. If, in addition, the graph joining points within b/√n is connected for fixed b, there are Ω_(b,c)(n^(1/6)) distinct rare distances. This applies, for example, to quasi-uniform planar meshes and full rectangular grids with bounded aspect ratio after normalization. Only a path of such steps between the endpoints of one diameter is needed. No convex-position, collinearity, or concyclicity assumption enters.

## Area estimate for a displacement

For any bounded measurable planar K with diameter at most D, take h of length 0<r≤D. If x,y lie in K∩(K−h), then x, x+h, y, y+h lie in K. Writing u=x−y in coordinates parallel and perpendicular to h, both |u+h| and |u−h| are at most D. Their squared sum gives |u|²≤D²−r², and the two component inequalities give |u_parallel|≤D−r. The intersection therefore fits into an axis-aligned rectangle with parallel width at most D−r and perpendicular width at most √(D²−r²). Its area is at most √(2D)(D−r)^(3/2). This uses differences between every pair of starting points, so the displayed quantities bound the full widths.

## Multiplicity of a single length

Write s=c/√n, take K to be the union of closed radius-s/4 disks around the sites, and put D=1+s/2. The disks are disjoint and any two points of K are at distance at most D. Each ordered site pair at distance d contributes a product of two disks of four-dimensional volume (πs²/16)². These product sets have disjoint interiors. For every point in each product the actual displacement h has length in [d−s/2,d+s/2]. By Fubini and the displacement-area estimate, if d≥s/2 the combined volume is at most

    ∫_{d−s/2≤|h|≤d+s/2} area(K∩(K−h)) dh
    ≤ 2πDs √(2D) (1−d+s)^(3/2).

Thus the number of ordered pairs at d is at most (512√2/π)D^(3/2)(1−d+s)^(3/2)/s³. For n large D≤2. With d≥1−κ n^(−1/3) and any fixed κ>0, eventually s≤κ n^(−1/3). Choosing κ sufficiently small as a function of c makes this bound at most n. Counting unordered pairs only improves the estimate.

## Distinct lengths in the shell

Fix endpoints p,q of a diameter and a path from p to q with every step of length at most t=b/√n. The function x↦|p−x| changes by at most t per step. For each threshold 1−δ+2jt between 1−δ and 1−t, take the first path point with pinned distance at least the threshold. Its distance belongs to the closed interval from that threshold to that threshold plus t. These intervals are disjoint. With δ=κ n^(−1/3) this yields at least δ/(2t)−1 distinct realized lengths in the shell, hence the asserted growth.

## Scope

The area argument and path counting give an ordinary mathematical proof. SeparatedShell.lean formalizes the coordinate inequality from the two diagonals. The measure estimate, path counting, and the unrestricted Erdős 132 root are outside that Lean lemma. An arbitrary finite set need not have the separation or path property.
