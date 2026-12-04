# Two full rank-eleven column curves through one original row

Let d=13293998056584952174157235 and write two positive rational
representations x³+y³=z³+w³=d. Put k=y/z and fix the original row
(x,y,kw). Its column through x has remaining pair sum k³d and its
column through kw has remaining pair sum d. Both column curves are
therefore rationally isomorphic to the same completely saturated
rank-eleven ordinary Mordell curve in w14_constructive/rank11/.
The pair sums here are sums of two *positive* cubes; this uses the
complementary real chamber of the earlier positive-difference group
search. The two column points are independent choices.

The exact height-form enumeration gives 28,467 unsigned rank-eleven
vectors; 9,439 yield unordered positive sum pairs, all checked by
exact arithmetic. rank22_rows.py regenerates the pairs from the same
vector file as fermat-full.md. The SHA-256 of its output and the ten
least-height pairs are in rank22_rows.json.

Take the four positive sum pairs with smallest maximum coordinate
numerator or denominator. For every unordered pair of different
representations and each of the four ways of choosing the shared
coordinate, this gives 24 positive distinct original rows. A column
through x is built from k times any one of the 9,439 sum pairs,
with its entries in increasing order (the other ordering is covered
by swapping the remaining two rows). A column through kw may use
either orientation of any sum pair. We omit the respective original
pair from each axis, since that would duplicate top-row entries. Thus
each row supplies 2(9439−1)² possible ordered column pairs. The remaining
two entries are forced and have no independent coefficient or height bound.

Let T=d+(kw)³ be the line sum, and S=k³u³+v³ be the partial second
row sum for the two chosen cube roots u,v. The last two missing cubed
values are T−S and T−(k³+1)d+S. At each usable good prime the sieve
requires both to be residue cubes, including zero. If either summand
has a nonintegral coordinate or a seed scaling is unusable, that prime
is conservatively skipped. For each core a cyclic Latin control is
checked at every usable prime. The native exact root gate is called
on any surviving full candidate. All 4,275,640,512 comparisons in
the 24 runs failed a local condition. This is not an exhaustive
calculation over either infinite rank-eleven group.

The raw rows and each prime list, exact top row, intermediate survivor
count, and final count are bound by the frozen files. No full positive
nine-cube witness or official root Lean verification arises from this
package.
