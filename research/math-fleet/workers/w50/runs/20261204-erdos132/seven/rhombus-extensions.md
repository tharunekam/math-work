# The ratio-three anchors with one long edge

The four anchors are two equilateral triangles of side one on opposite sides of a common edge. Indeed, choose the two anchors outside the long edge as the ends of a unit horizontal segment. Both remaining anchors have unit distance to both endpoints, so they are the two intersections of the unit circles. After a similarity their coordinates are (0,0), (1,0), (1/2,√3/2), (1/2,−√3/2).

For an extension at Cartesian coordinates (s,t), let a,b,c,d be its squared distances to those four anchors in that order. In the chart U=2s, V=2√3t one has

    c+d=a+b+1,    U=a−b+1,    V=d−c,
    3U²+V²=12a.

If y>3 is the rare squared diameter, every code entry is in {1,3,y}. The [enumerator](rhombus_extensions.py) takes the gcd of the two polynomial constraints for each of the 81 ordered codes and tests its real roots above three. No code has both constraints identically zero. All surviving codes force y=4. Their six possible chart coordinates are (−2,0), (−1,±3), (3,±3) and (4,0).

Three distinct extensions give 20 triples to test. The squared distance between chart sites is [3(ΔU)²+(ΔV)²]/12. Only two triples have all pairwise distances at most the diameter. They are the three leftmost or the three rightmost candidates. In either case their union with the anchors has squared lengths 1,3,4 of multiplicities 12,6,3. Thus the squared length 3 cannot be frequent. [Exact output](rhombus-extensions.txt).

This proof gives a small, independent arithmetic check of this anchor orbit, alongside the full seven-site enumeration. It also specifies the real polynomial identities and finite tables needed for a Lean proof. The calculation here runs under Python and SymPy.
