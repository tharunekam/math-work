# A one-row exchange identity at a stellar split

Let D be the signed tetrahedral boundary with n columns, one of them belonging to σ. During a stellar subdivision suppose a 2+2 split leaves a square unit on n+1 old physical ridges R after the two internal tree rows are contracted. Denote the old σ-column by c, and its two partial incidence columns by p and q with c=p+q after the coherent stellar orientations. For an ordering of R let γ be its signed maximal-cofactor vector for the old (n+1)-by-n matrix. Thus γ transposed times D restricted to R is zero and |γ⋅p|=1. Write r_i,r_j for the two σ-ridges in the first group, and e for their common tetrahedral edge. Put S=R minus these two rows in a fixed order.

For any occupied old triangle u, define F(u) as the determinant on the ordered n rows consisting of S and then u. A physical edge coboundary vanishes on every column of D. Writing ε(u) for the incidence of e in the boundary of u and using determinant linearity in the last row gives

```text
sum_{u outside R, u contains e} ε(u) F(u)
    = −ε(r_i)F(r_i) − ε(r_j)F(r_j).
```

Terms from all other rows of R vanish by repetition. The two determinants on the right are γ_j and −γ_i with a common overall sign, since both arise by deleting one row of R. The edge signs satisfy ε(r_i)c_i+ε(r_j)c_j=0 by the tetrahedral boundary identity. Consequently the absolute value of the displayed sum is |γ_i c_i+γ_j c_j|=|γ⋅p|=1. The other within-group edge has the same identity with q instead of p.

In particular each within-group edge has an outside occupied triangle. If it has just one, that triangle and the n−1 rows of S constitute an actual coarse unit. A putative failure of all coarse units using at most one outside row therefore requires at least two missing-from-R occupied triangles at each within-group edge. At each of the four crossing edges, the original zero-exchange cofactor argument requires at least one. All eight outside triangles are distinct: a triangle containing two tetrahedral edges either cannot exist when the edges are disjoint, or must be one of σ's four selected faces.

In the physical example in `PHYSICAL-LOCAL-DEFECT.md`, the edge (667,766) has exactly one triangle outside R, namely (667,713,766). The signed-forest check of the resulting actual 4,860-by-4,860 minor gives determinant of magnitude one with residual branch sum −1. The other internal edge (268,698) also has a unique outside triangle, (268,299,698), and the corresponding physical tree contraction has branch sum +1. The identity holds even when several outside triangles contribute nonzero determinants of opposite signs.
