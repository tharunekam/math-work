# Generalized weights of the 32 residual ternary columns

Assume a regular projective realization of the [extremal abstract degree profile](EXTREMAL-PACKING.md). Write \(p\) for the weight-12 pivot and \(C\) for the 32 weight-three short axes. Every zero-weight short is on its unique pivot host. Each of the 72 hosts missing \(p\) consequently contains four members of \(C\), and every point of \(C\) is on exactly nine such residual hosts. Its 27 neighbors across these hosts are distinct, so exactly four of the other 31 vertices are missing as residual neighbors. Relative to the residual hosts any point outside \(C\) has incidence at most one; the pivot and zero shorts have incidence zero.

## Four-dimensional sections meet at most eight residual columns

Let \(t=|C\cap K|\) for a four-dimensional vector space \(K\). At least \(\binom t2-2t=t(t-5)/2\) internal pairs are residual neighbors, since missing degree is four. At most one residual host is contained in \(K\): two contained projective planes would share a line. Write \(a\in\{0,1\}\) for this count. Let \(s\) be the number of residual hosts meeting \(K\) in a secant to \(C\cap K\). Then the number of internal residual neighbor pairs is \(6a+s\). Each such crossing secant uses two nonshort points of \(K\), which are distinct between hosts and disjoint from the nine nonshort points of each full contained host. Thus
\[
  t(t-5)\le12a+2s\le40-t+3a\le43-t .
\]
If \(t\ge9\), the inequality fails already at \(9\). Hence \(t\le8\).

If \(t=8\) and \(a=0\), the maximum number of compatible secants on an eight-cap of \(\operatorname{PG}(3,3)\) is 12 by the [exact matching census](rank-four-weight-receipt.json). Hence all bounds on internal residual pairs are sharp: \(s=12\), every section point misses just four other section points, and each of the remaining 24 residual columns is a residual neighbor of every section point.

## Five-dimensional sections meet at most thirteen residual columns

All residual hosts meet a five-dimensional \(K\). Let \(a,b,c\) count those with vector intersections of dimensions three, two, and one. The short incidence count gives \(9t\le4a+2b+c=72+3a+b\). The ordinary point incidences of the residual hosts in \(K\) equal \(13a+4b+c=72+12a+3b\). They are at most \(121+8t\) because the \(t\) points have degree nine and each of the other \(121-t\) has degree at most one. Substitution gives
\[
                         3a+19t\le265 .
\]
Thus \(t\le13\). If \(t=13\), then \(a\le6\). At least \(13(13-5)/2=52\) internal residual pairs are hosted. Since \(b\le51-4a\) by ordinary incidence, the hosted count is at most \(6a+b\le51+2a\), so \(a\ge1\).

## Code consequences

The [rank-seven ternary linear code](EXTREMAL-RESIDUAL-CODE.md) obtained from \(C\) has generalized Hamming weights
\[
  d_1\ge13,\qquad d_2\ge19,\qquad d_3\ge24,\qquad
  d_4=28,\qquad d_5=30,\qquad d_6=31,\qquad d_7=32.
\]
Indeed generalized weight \(d_i\) is 32 minus the largest number of columns in a codimension-\(i\) vector subspace. The rank-three maximum of four is attained by the 72 residual host planes; the line and point maxima are two and one because the columns are a cap.

The six-dimensional subcode obtained from forms annihilating \(p\) has \(d_2\ge20\) since any rank-five section through \(p\) has total weight at most 48 and contributes \(12+3t\). It also has \(d_3\ge24\) and \(d_4\ge29\): a rank-three space through \(p\) contains at most three other short axes. [Rank-five endpoint obstruction](RANK-FIVE-PERFECT-SECTION.md)
