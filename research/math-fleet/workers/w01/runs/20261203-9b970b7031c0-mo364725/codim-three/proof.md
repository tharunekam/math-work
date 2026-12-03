# Integral-acyclic extension in codimension three

Let X be an integral-acyclic n-dimensional simplicial complex on m=n+3 vertices, with n positive. There exists an integral-acyclic n-complex Y containing X and all n-vertex faces. This result uses the registered augmented integer chain definitions.

For a set S of vertices, each u in S and v outside S defines a top-dimensional simplex by omitting the pair u,v. At least one of these crossing simplices is absent from X whenever S and its complement are nonempty. To prove this, give the full simplex its canonical orientation, take its boundary, and keep just the facets opposite S. The boundary c of the resulting chain is supported on crossing simplices. On a simplex missing two vertices in S the two contributions cancel by boundary-squared-zero. If neither is in S both contributions vanish. On a crossing simplex there is one contribution of absolute value one. If all crossing simplices belonged to X, c would be a nonzero integral top cycle of X. Integral acyclicity and the dimension bound forbid this.

Choose a vertex r and start with the cone containing the nonempty faces whose cardinality after erasing r is at most n+1. This cone contains X and every n-vertex face. The simplex opposite r is absent, and the simplices opposite all other vertices are present. Mark r processed.

At each stage, let S be the processed vertices. The simplex opposite a vertex is present precisely when that vertex remains unprocessed. If S is proper, take a crossing pair u in S and v outside S whose complementary top simplex e is absent from X. Its only proper coface in the current complex is the simplex opposite v. In fact the only other candidates are the simplex opposite u and the full vertex simplex, both already absent. Collapse e with its unique proper coface and mark v processed. This preserves the inclusion of X, every n-vertex face, and exact integral acyclicity. The process ends because the processed set increases in a finite ambient set.

After all vertices are processed, no face of more than n+1 vertices remains. A top face of X still belongs to the extension, giving the exact dimension. The construction also works when no explicit singleton hypothesis is supplied. With the registered assumption that X includes all vertices, the extension has the same vertex set.

The supplementary theorem is local. The separate-module kernel check and dependency hashes are in the adjacent receipt.
