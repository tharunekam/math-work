# The golden ratio and the diameter graph

Let D>d be the two largest distances and put λ=D/d. If λ>(1+√5)/2, the nonisolated diameter graph is a star or a triangle with all leaves at one vertex. At equality the only new obstruction on four sites is the ordinary isosceles trapezoid formed by deleting a vertex of a regular pentagon.

Indeed, two disjoint diameter edges with no cross diameter edge imply 2D²≤4d² by the squared-distance midpoint identity. Now suppose there is exactly one cross diameter edge, so the four vertices form an induced three-edge diameter path AU, UV, VB. Let v be the unit vector directed from U to V. Expanding the squared distances gives

    2D〈A−B,v〉 = |A−U|²−|A−V|²−|B−U|²+|B−V|² ≥ 2D²−2d².
    〈A−B,v〉 ≤ |A−B| ≤ d.

Thus D²≤d²+dD. At the positive root every inequality is an equality: |A−V|=|B−U|=|A−B|=d and A−B=dv. Taking U=(0,0), V=(D,0), this places B horizontally at d²/(2D), A at D−d²/(2D), with the same perpendicular coordinate of absolute value √(d²−d⁴/(4D²)). Those are exactly the four pentagon vertices, up to reflection. Alternatively the displayed lengths determine the labeled trapezoid uniquely, and a regular pentagon with one vertex removed realizes them. Its three diameter edges certify sharpness for the graph assertion.

With the strict inequality, disjoint diameter edges require two cross diameter edges. No two sites have two common diameter mates. The graph argument in [the large-gap theorem](https://github.com/tharunekam/math-work/commit/5ae8ee81548647740265e10d56f6997b88ffeb91) then gives the asserted classification. All assertions in this note concern the geometric graph; the rare-distance theorem currently established by that argument uses λ≥√3.
