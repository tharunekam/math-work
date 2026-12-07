# Capped deletions at twelve sites

Let P consist of twelve distinct points in the Euclidean plane. If P determines
at least six lengths and at most one length has unordered multiplicity at most
twelve, the saturation calculation gives exactly six lengths. The diameter
occurs on one pair, and each of the five other lengths occurs on thirteen
pairs. Let B be one of the two eleven-site deletions at its endpoints. The
five positive lengths persist in B and every multiplicity is at most thirteen.

Suppose the following small classification input holds for the ten-site
deletions of both such B. Every deletion has five lengths, and the sorted
multiplicities are one of

* A = (3,8,9,12,13),
* B = (5,10,10,10,10),
* C = (9,9,9,9,9).

These three profiles are exactly the cap-thirteen entries of the nineteen
primary ten-site five-colour words at
alonamit1729/planar-distance-sets revision
f60293a1805d5574a842e128c09d9d1d884dc78c.
Using them as an explicit physical input gives at least two rare lengths in P.

## Integer incidence calculation

Order the five hues of an eleven-site deletion by their total pair counts H.
They sum to 55. Each count is between 3 and 13. There are thirty such sorted
five-tuples. For a site v its five incident counts q are obtained by subtracting
a permutation of A, B or C from H, componentwise, with all differences
nonnegative. Each q sums to ten. If x_q is the number of sites of each type,
then the equations are

    sum_q x_q = 11
    sum_q q_j x_q = 2 H_j     for each of the five hues j.

The second formula counts each pair once from either endpoint. The program
checks/twelve_capped_histograms.py lists the candidate site types for each H.
It tests these five identities by subtracting one allowed nonnegative row at
each of eleven levels, with memoization. Coordinate bounds at the remaining
number of levels prune states. This gives exactly the parent spectra
(9,10,10,13,13) and (11,11,11,11,11). Its complete positive witnesses and the
separate search for an unbalanced profile with at most three large rows are
recorded in certificates/twelve-capped/histogram-only.json.

## Excluding a nonregular profile

Call a row large if some hue has at least six neighbours at its center. Four
large rows would select four circles with distinct centers, each containing
at least six of the eleven sites. A pair of these circles has at most two
common sites. The first two terms of inclusion-exclusion give at least
4*6 - 2*6 = 12 sites in their union. Thus there are at most three large rows.

For H=(9,10,10,13,13), a card of type A must place 12 and 13 in the last two
coordinates. Its hue of count 3 leaves a row degree at least 9-3=6. A card of
type B must put its 5 in the first coordinate, so its final two counts sum
to twenty. For numbers a,b,c of the three card types, double counting the
last two hues of the deletions gives 25a+20b+18c=9*26. Together with
a+b+c=11 this gives 7a+2b=36, which forces a at least four. This contradicts
the circle bound.

For H=(11,11,11,11,11), type A cannot occur. A type B card gives one degree
6 and four degrees 1; a type C card gives five degrees 2. Let b count type B
cards and let b_j count the cards with degree 6 at hue j. Summing the degrees
at that hue gives 2*11=2(11-b)+b+5b_j, hence b=5b_j for every j. If positive,
b is at least five; all its sites give large rows. Thus b=0. Every row at
every site has two neighbours of each length.

Both endpoint deletions of P are therefore balanced. The independently
formalized geometric result EvenDeletionTransfer.even_of_balanced_deletions
then contradicts the hypothesized single rare length. The catalogue-free
Euclidean claim still requires the ten-site histogram coverage stated above.

## Formal artifacts

finite/TwelveHistogramIncidence.lean records the 30 concrete systems with
nonnegative integer multiplicities. finite/ElevenHeavyCenters.lean applies the
two-circle overlap theorem. The separate 31-word transfer uses the stronger
hypothesis that the endpoint deletions admit full geometric charts, through
finite/ElevenCappedCatalogue.lean and finite/TwelveCappedCatalogue.lean.
