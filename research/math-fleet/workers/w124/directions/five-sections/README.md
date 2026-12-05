# Five disjoint direction projections and seven simultaneous external planes

The five consecutive 13-subsets of directions 1 through 65 partition all directions except 66. On each group, the translates modulo 13 of (0,1,4) and (0,2,7) form a Steiner triple system. A simultaneous translation acts on the five groups and fixes direction 66. Each model includes all thirteen translates of (1,14,27,40,53,66). These cover every direction pair through 66.

In the seven-section model, three of the groups share secants along the edges of a triangle. A shared six-direction block is precisely the union of one triple from each of its two groups. The remaining two groups have no shared secants. Choose one signed external plane on each vertex group of the triangle, and both opposite sections on the two other groups. The prescribed local triples are compatible in every rooted plane. The seven resulting external planes are pairwise disjoint, constituting 91 nonroot points on 65 directions.

| External planes | Direction blocks | Ambient triples | Covered pairs | Missing pairs | Closed planes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 78 | 1,626 | 4,878 | 3,900 | 83 |
| 6 | 91 | 1,886 | 5,658 | 3,120 | 97 |
| 7 | 104 | 2,146 | 6,438 | 2,340 | 111 |

The seven-section verifier independently generated the hull of every one of the 28,860 noncollinear triples in the listed planes. It also checked all 28,860 choices of a plane line and a point in that plane off the line, confirming exactly three parallel lines in each case. It read the concrete line tables without importing the orbit search or gluing program. The five- and six-section certificates were independently verified in the same way.

These particular direction packings are maximal under adding a six-block. Without direction 66, a six-block contains two directions in one of the five groups, a pair already covered by its inner triple system. With direction 66 all pairs through that point are already covered. The three constructions show that all five projection groups can coexist with multiple signed sections. A complete direction design with the same five projected systems would instead need no shared secants. Neither the ambient Steiner system nor the full geometry is complete in any of these examples.

To reproduce the seven-section construction from this directory:

```sh
python3 -B construct.py 7
python3 -B ../multiple/glue.py model7/directions.txt model7/sections.json --lines model7/ambient-lines.txt
python3 -B check.py model7
```
