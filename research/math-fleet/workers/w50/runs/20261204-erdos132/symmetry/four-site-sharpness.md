# Sharpness at four sites

Take the points `a=(0,0)`, `b=(2,0)`, `c=(3,√3)` and `d=(1,√3)`, in that cyclic order. The two diagonals have the common midpoint `o=(3/2,√3/2)`. Reflection through `o` interchanges `a,c` and `b,d`.

The functionals `−x`, `2x−√3y`, `x` and `−2x+√3y` attain their unique maxima at `a,b,c,d`, respectively. Thus all four sites are in convex position. The squared distances in the order `ab,ac,ad,bc,bd,cd` are `4,12,4,4,4,4`. Five unordered pairs have distance 2, exceeding the four-site rarity threshold. The single remaining pair has distance `2√3`. The set of rare distances is precisely `{2√3}`.

This shows that a universal two-rare theorem for centrally symmetric planar configurations with a convex core omitting at most two points cannot extend from five sites down to four. The coordinate model is the same one used by leandromusser in Erdős 94 review [#195367](https://github.com/lefttosolve2/open-math-agents/issues/195367) and reused in the W118 disproof of the second-peel bound. The Lean source here checks the separate rare-distance profile, central symmetry and convexity assertions against the Erdős 132 canonical definitions.
