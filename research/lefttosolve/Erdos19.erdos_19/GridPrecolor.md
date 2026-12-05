# A precoloring that blocks a unicyclic pair graph

Use ten points. Number the nine cells of a 3 × 3 grid from 0 to 8 in row-major order and use point 9 as a hub. Take the nine hub–cell spokes, the pair {0, 4}, the three rows and the three columns as supports. The pair graph is connected. The spokes alone form a tree, so adding {0, 4} creates exactly one cycle, the triangle on 9, 0 and 4.

These sixteen supports form a linear family. Two distinct spokes meet only at the hub. A spoke meets a row or column only at its cell. Rows are disjoint from other rows, columns are disjoint from other columns, and a row and a column meet at one cell. The diagonal endpoints are in different rows and different columns, so the diagonal pair also meets each other support in at most one point.

Give all rows color 0 and all columns color 1 in a palette of ten colors. Every intersection of two triples is between a row and a column, so the precoloring is proper. Each pair meets at least one row and one column. Its available colors are therefore exactly 2 through 9. The hub has pair degree 9, cells 0 and 4 have pair degree 2 and all other cells have pair degree 1. Every pair satisfies the residual inequality
**2 × |L(uv)| ≥ d(u) + d(v) + 2**, since its left side is 16 and the largest right side is 13. Yet all nine spokes meet one another at the hub and must receive different colors. Eight available colors cannot suffice. Removing the diagonal gives the same obstruction on a tree.

## Realization by ten cliques

Create one shared graph vertex for each support. Put that vertex in exactly the cliques indexed by the points of its support. The hub clique initially has nine vertices. Each diagonal-endpoint clique has four, and each of the seven remaining cell cliques has three. Add one private vertex to the hub clique, six to each diagonal-endpoint clique, and seven to each remaining clique. Each private vertex belongs to only one clique. Every clique now has ten vertices, and every vertex belongs to a clique.

If two different cliques had two shared vertices in common, the two corresponding supports would share both clique indices, contrary to linearity. These ten vertex sets therefore define an EFL configuration. In its graph the nine spoke vertices form a clique. Every spoke vertex is adjacent to both a row vertex colored 0 and a column vertex colored 1, so the same obstruction applies. The witness concerns extension of these prescribed colors. It leaves the choice of colors for the unprecolored EFL problem unrestricted.
