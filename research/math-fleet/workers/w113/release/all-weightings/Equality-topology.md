# Topology of the Vega13 extremizers

The space X of labelled probability weightings attaining the sparse-half bound 1/50 on the registered Vega13 graph is **homotopy equivalent to a bouquet of five circles**. The quotient of X by all eight graph automorphisms is **contractible**.

The equality characterization in 34d7b1dba590b20ecad500757b9942ac235c973e identifies X with a finite polytopal complex. For a cyclic support S, the five occupied colour classes each have mass 1/5. Its closed cell is the product of the corresponding five scaled simplices. Its interior consists of exactly the weightings with positive support S. On each common face the classes agree up to relabeling. Thus face inclusion is inclusion of support masks. Counting by dimension gives 66 vertices, 148 edges, 94 two-cells and 16 three-cells.

## Labelled homotopy type

The certificate gives 129 elementary free-facet collapses. In order, 16 delete a three-cell with a free two-face, 78 delete a two-cell with a free edge, and 35 delete a free vertex and its incident edge. The remaining graph has 31 vertices and 35 edges and is connected. Contracting its displayed spanning tree yields five loops. The five fundamental loops in the original one-skeleton have lengths 8, 12, 13, 8 and 8. Along each edge one continuously transfers weight between two vertices of the same cyclic class.

It follows that the fundamental group is free on five generators, the integral first homology group is free abelian of rank five, and all higher homotopy and integral homology groups vanish.

## Relabeling

Enumerating adjacency-preserving permutations gives the dihedral group of order eight. A simplex of the barycentric subdivision is a chain of strictly nested support masks. Different faces of one simplex use different sets of face dimensions. Consequently, no two of its own faces are identified when taking the quotient. Orbits of simplices give a regular cell complex. The original subdivision has face numbers (324,1376,1720,672). Its orbit complex has face numbers (48,178,215,84). The certificate gives 262 more elementary free-facet collapses. The only cell left is the barycentric vertex for the orbit of mask 3693.

## Symmetry action on first homology

Let r be the permutation with images (12,7,10,11,4,8,9,2,6,5,1,0,3) and let s have images (11,10,7,12,4,5,6,2,9,8,1,0,3), both in vertex order 0 through 12. They generate the full group and satisfy r⁴=s²=1, srs=r⁻¹. The first-homology character on the classes of 1, r², r, s, rs is (5,1,1,−1,−3).

On a preserved support S, the sign on the tangent space of its cell is the product of the sign on S and the sign on its five classes. Indeed the tangent space is the kernel of the map from coordinates to class sums. The oriented fixed cells determine the traces on cellular chains. The alternating trace on homology is 1 minus the first-homology trace, since X is connected and its positive-dimensional homology occurs entirely in degree one. If χₐᵦ sends r to a and s to b, the rational representation is two copies of χ₊₋, one copy of χ₋₊ and one standard two-dimensional dihedral representation. In particular there are no nonzero invariant rational first-homology classes.

Run `node verify_equality_topology.mjs` in this directory. It authenticates the original cyclic registry, checks each occupied graph row and facet partition, regenerates every collapse, verifies the fundamental cycles and computes the signed traces directly from the eight original-label automorphisms.
