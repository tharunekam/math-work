# A weight-32 plane must miss at least six hosts

Assume that a projective plane \(K\) attains the [upper bound 32](PLANE-WEIGHT-32.md). Since any three short weights sum to at most 31, its four shorts form a quadrangle \(U\). Reuse the [three exterior forms and fibre counts](PLANE-WEIGHT-33.md). Here \(d=4\), the weight outside \(K\) is 76, and at most twelve hosts miss \(U\). Write \(h\) for the number of these that miss the projective plane \(K\) itself. Then **\(h\ge6\)**; in fact \(h\in\{6,9,12\}\).

For each exterior form let \(n_1\) count exceptional hosts meeting \(K\) in a point of its kernel and \(n_2\) those meeting \(K\) in its full exterior line. The pencil sum is \(h+3n_1+9n_2=12\), so \(h\) is a multiple of three. There is at most one dimension-two exceptional host, since its exterior line consists of nonshort points and any two exterior lines meet. Let \(T\) be the set of quotient directions of positive exterior weight. The summed fibre bound gives
\[
 9\cdot76\le27|T|+16\cdot12,\qquad |T|\ge19 .
\]

## The case \(h=0\)

The following estimate works at any deficit \(d\) with \(h=0\). For an exterior form \(\lambda\), write \(n_\lambda(y)\) for its incidence count at \(y\) from the \(n_1=d-3n_2\) eligible projected lines. The common residue function \(F_y\bmod3\) agrees with \(n_\lambda(y)\bmod3\). Let \(S\) be its nonzero support. Each \(\lambda\) uses at least \(|S|\) line incidences on \(S\). Every point of \(T\setminus S\) meeting any exceptional projected line uses at least three remaining incidences for some \(\lambda\), since every exceptional centre point lies on an exterior line. All other such points must be projections of dimension-two exceptional hosts, one quotient point per such host. With \(e\) their total number, the three lists of lines have altogether \(4(3d-3e)\) incidences. Hence
\[
 3(|T|-|S|-e)\le4(3d-3e)-3|S|,\qquad |T|\le4d-3e.
\]
This gives at most 16 directions when \(d=4\).

## The case \(h=3\)

The three dimension-zero projections coincide in a plane \(P\). At least 33 weight is required outside the hyperplane \(K+P\).

First suppose there is no dimension-two exceptional host. Each form has three eligible projected lines. The nine resulting incidences with exterior forms come from at most seven dimension-one exceptional hosts. Indeed the three exterior lines of \(K\) contain six points lying on a single exterior line and three lying on two. Distinct exceptional centres are distinct nonshort points. Eight such points would cause at least \(6+2\cdot2=10\) incidences, above nine.

Outside \(P\), each projected line has at most three directions. Repeating the common residue sum argument from the first case, now on the complement of \(P\), bounds the number \(u\) of positive directions there by nine. If \(u\le8\), the fibre inequality summed on these directions bounds nine times their weight by \(27\cdot8+10\cdot7=286<9\cdot33\). Each dimension-one exceptional host contributes at most ten in this sum: if its projected line has \(j\) of the chosen directions, it contributes \(3j\) ordinary incidences and at most \(\min(4,2j)\) short incidences, giving \(4\min(4,2j)-3j\le10\) for \(0\le j\le3\).

If \(u=9\), the common-residue incidence estimate is an equality. More explicitly, if \(S\) is the nonzero residue support outside \(P\), then at least \(3|S|+3(9-|S|)=27\) incidences of the three line lists must occur at these nine directions. There are at most 27 such incidences anywhere outside \(P\). Hence every eligible line contributes all three of its exterior directions there. Each exceptional host now contributes at most \(16-9=7\), giving \(9W_{\rm out}\le27\cdot9+7\cdot7=292<297\).

Finally suppose a dimension-two exceptional host occurs. For its exterior form there are zero eligible dimension-one hosts, so all fibre weights outside \(P\) are divisible by three. Each of the other two exterior forms has three eligible projected lines. A positive weight can occur only at their triple intersection for one of those forms, or at the dimension-two host's single projected point. There are at most seven exterior directions of positive weight. The fibre bound using at most six dimension-one exceptional hosts and one dimension-two gives \(9F_y\le27+6\cdot5+7=64\), hence \(F_y\le6\) by divisibility. Weight six requires a contribution of at least 27 above the ordinary baseline, so both lists of three dimension-one projections must pass through this direction: if just one list does, the excess is at most \(3\cdot5+7=22\). If the six labelled lines are not all the same, at most one direction meets them all. The resulting outside weight is at most \(6+6\cdot3=24\). If they are all the same, at most three exterior directions of that line plus the projection of the dimension-two host can occur, again of total weight at most 24. This excludes \(h=3\).
