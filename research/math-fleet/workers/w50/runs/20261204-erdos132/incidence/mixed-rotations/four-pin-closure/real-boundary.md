# Real boundary closure from the observer enclosure

Scale the original diameter chart by three. The two small circle centers become 1 and 2 and their radius becomes one. A possible outside equilateral triangle has squared side 3. The preceding classification says each of its vertices is on a small circle boundary or is a real point 0<x<3, and all its points stay at height at most one. The actual seven abscissas never enter the continuous argument.

With a real first vertex x, write the others as (x+u,v) and (x+w,t). Their side equations give u²+v²=w²+t²=3 and uw+vt=3/2. Squaring vt=3/2−uw gives 4(u²−uw+w²)=9, including all horizontal and vertical cases. If the second vertex also is real, the third has squared height 9/4, outside both disks. Thus when the real first vertex needs testing, both other vertices lie on circle boundaries. Write p=x−h,q=x−k for their centers h,k∈{1,2}. The circle equations give p²+2=−2pu and q²+2=−2qw. It follows that

    D(p,q)=q²(p²+2)²−pq(p²+2)(q²+2)+p²(q²+2)²−9p²q²=0.

For mixed centers D(x−1,x−2)=t(2+2t−t²) with t=x(3−x). Since 0<t≤9/4 the latter factor is positive: t²≤9t/4 gives 2+2t−t²≥2−t/4>0. Thus the centers agree. In that case D(p,p)=p²(p−1)(p+1)(p−2)(p+2). The interval gives −2<p<2, and p=0 contradicts p²+2=−2pu. Hence p²=1 and the first vertex is on precisely the same boundary as the others. Applying this to any vertex shows the whole prospective equilateral block lies on the boundary union. The original boundary-torsion argument excludes it. This removes any dependence on the seven numerical coordinates at this final stage while retaining the prior classification that every nonboundary site is real and in the strict diameter segment.

FourPinCircleGeometry.lean implements the real-coordinate proof and its symmetric three-site endpoint. FourPinResidues.lean independently computes the original 28 characteristic-241 determinant entries by stock kernel reduction, including the reduction of every supplied seven-site power-basis row. It uses only Init. Hosted compilation results must be read separately from the source, and no full unconditional kernel proof of the finite-rotation theorem follows solely from these files.
