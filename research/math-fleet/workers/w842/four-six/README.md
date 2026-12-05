# Avoided palette sizes from four- and six-point blocks

This research checkpoint treats the two shapes with four vertices and three colors
and six vertices and seven colors. When blocks have disjoint color palettes and
every cross edge has its own color, the internal count is T(n)−3a−8b where
4a+6b≤n and T(n)=n(n−1)/2. The induced counts obey the same constraint.

With deficit r, the least vertex cost is obtained with a=(3r mod 8) and
b=(r−3a)/8 whenever these numbers are nonnegative integers. Replacing eight
four-point blocks by three six-point blocks saves 14 vertices without changing
the color deficit. For r≥14 this minimal cost is at most (3r+49)/4.
The next triangular number, or one beyond it, gives an elementary analytic
tail for k≥3404. Exhaustion below this bound gives 226 missing internal palette
sizes, the last at 3147. Adding one or two common colors yields 432 distinct
targets. Two independent finite computations, direct block loops and a
normalized representation test, agree at all 3,404 inputs.

There are 43,828 pairs with m on this list and c>m for which neither shift
supplies the full palette, including 13 with c≤10. An independent homogeneous
search is supplying concrete witnesses. A second simple construction uses
monochrome triangles in addition to the four- and six-point blocks. It still
excludes 14 internally and can provide the full palette for the remaining m=16
examples. The Lean sources in this directory await a completed fresh kernel
audit. The graph theorem for these 432 targets has not been submitted.

The 77-target graph theorem is undergoing verification separately in its immutable hosted
request. The public notes of @ordinarybob already give uniform triangular
families that overlap this work, including m=16, as well as a finite computation.
