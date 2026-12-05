# Deletion colorings in uniform linear families

Let K be a linear family of distinct r-element subsets of an n-point set.
Write m=|K|, d=⌊(n−1)/(r−1)⌋ and H=2(d+(r−1)²)+r². Suppose r≥3
and n≥2r²−r. The following ordinary argument gives an n-coloring into
matchings whenever m+H≤3n. The same argument works for every subfamily
with these fixed ambient parameters. The Lean files in this packet verify
the whole range in `uniform_range` and transfer it to the registered graph in
`uniform_configuration_chromaticNumber`. Both were kernel-checked in
[run 47471134727](https://github.com/tharunekam/math-work/actions/runs/47471134727).

**Deletion.** Choose an inclusion-minimal counterexample and remove a line x.
Color the remainder using the n available colors. An unused color absorbs x.
If a color has exactly one member y and x misses y, put x there. Suppose x
meets y. If a third class has no line meeting both, split that class into the
members disjoint from x and the rest. The first part takes x, the second
takes y. Reuse the third class's color and y's old color for the two parts.
Otherwise each of the n−1 other classes supplies a distinct line meeting
both x and y. Together with x and y this is a common closed neighborhood of
size at least n+1, whereas its size is at most d+(r−1)²≤n. The latter bound
counts lines through the common point separately from lines determined by a
pair of points off the intersection. Hence all n classes may be assumed to
have at least two members, and all meet x.

**Two possible swaps.** At each point of x, the other incident lines have
disjoint (r−1)-element complements of that point, all outside x. At most
⌊(n−r)/(r−1)⌋=d−1 such lines pass through each point. Thus the total number
of lines blocking x is at most r(d−1). If b classes have a unique blocker,
there are at least 2n−b blockers. With n=1+(r−1)d+s, 0≤s<r−1, this gives
b≥(r−2)d+r+2+2s. The rank cutoff gives d≥2r+1, so b exceeds both d and
r(r−1)+1. A pairwise-intersecting uniform linear family has size at most
max(d,r(r−1)+1). Indeed a pencil has at most d lines. In a nonpencil there
is, for each point of a fixed line, a transversal line missing that point.
It bounds that point's degree by r. Therefore two of the b distinguished
blockers, y and z, are disjoint and come from different classes.

**Absorption.** If there are p classes of size two, then m−1≥3n−p. Thus
m+H≤3n gives p≥H+1. Apply `three_hole_absorption` to *all* two-member
classes. Counting lines meeting both of x,y or both of x,z costs at most
d+(r−1)² each. Counting lines meeting both disjoint y,z costs at most r².
If all classes blocked all three lines, each pair class would contribute a
different line to these counts, contradicting p>H. A free class for x
finishes immediately. If a class is free for y, it differs from the class
containing y since y is nonempty. Replace y with x in its original class,
then put y in the free class. The alternative for z is identical.

For instance, the sufficient bound is m≤2300 at r=4,n=1000. The argument
above concerns uniform linear families in the specified range; the
unrestricted Erdős 19 conjecture and its other reduction branches remain open
in this packet.
