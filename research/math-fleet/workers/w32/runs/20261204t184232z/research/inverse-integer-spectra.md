# Inverting a finite cross-distance spectrum in the integer plane

**Finite construction.** Sixteen points of each color realize all 256 entries of a squared-distance matrix using the seven integers \(1,5,9,13,17,25,29\). The matrix has rank four over \(\mathbf Q\). Subtracting its first row and column in the usual mixed difference gives rank two. Among all integer configurations with squared distances in this seven-value spectrum, sixteen is the maximum balanced size.

## The configuration

The following rows specify the occupied horizontal coordinates for each integer height.

| Height | \(x\) in \(A\) | \(x\) in \(B\) |
|---:|---|---|
| \(-4\) | \(-4,-2\) | \(-3,-1\) |
| \(-3\) | \(-5,-3,-1\) | \(-4,-2,0\) |
| \(-2\) | \(-4,-2,0\) | \(-5,-3,-1\) |
| \(-1\) | \(-5,-3,-1\) | \(-4,-2,0\) |
| \(0\) | \(-4,-2,0\) | \(-5,-3,-1\) |
| \(1\) | \(-3,-1\) | \(-4,-2\) |

The supports are disjoint by parity. The accompanying JSON gives the coordinates and every entry of the matrix. The program evaluates each squared distance as an exact integer and computes both ranks by exact elimination over integers, preserving rational row rank.

## Exhaustion over all positions

Let \(S\) be a finite set of positive integer squared distances. Translate a nonempty candidate in \(\mathbf Z^2\) until \(0\in A\). Define
\[
 V=\{v\in\mathbf Z^2:\|v\|^2\in S\}.
\]
Then \(B\subseteq V\). If \(a\in A\), choose any \(b\in B\). Since \(a-b\in V\), we have \(a\in V+V\). Both candidate universes are finite and depend only on \(S\). This removes any need to specify a search window or assume a shape for the point sets.

For \(a\in V+V\) let \(N(a)=\{b\in V:\|a-b\|^2\in S\}\). To decide whether both sides can have size \(t\), begin with \(B_0=V\) and enumerate distinct intersections of the \(N(a)\), retaining those of size at least \(t\). For an intersection \(T\), count rows \(a\) for which \(T\subseteq N(a)\). If there are at least \(t\), choose \(t\) supporting rows and \(t\) members of \(T\). The returned witness includes the origin and is checked by direct enumeration of its complete cross product.

Conversely, any witness of size \(t\) has \(B\) in every intersection formed from its \(t\) chosen rows. Each intermediate intersection has size at least \(t\) and every chosen row has degree at least \(t\). The exhaustive search therefore reaches a state with at least \(t\) supporting rows. Inclusion of the origin is harmless because its neighborhood is \(V\).

## The finite spectrum experiment

The input universe comprised all fourteen odd sums of two integer squares at most 65,
\[
 U=\{1,5,9,13,17,25,29,37,41,45,49,53,61,65\}.
\]
Odd norms allow opposite checkerboard parities and include values with several Gaussian prime allocations, such as 25 and 65. For each subset \(S\subseteq U\) of size \(k=2,\ldots,7\), the program decided whether balanced size \(2k+1\) is possible. All 9,893 decisions finished. Two initial seven-value searches required a second run with the recorded larger state cap.

| Number of values \(k\) | Subsets of \(U\) searched | Largest balanced \(n\) among them | One attaining spectrum |
|---:|---:|---:|---|
| 2 | 91 | 4 | \(1,5\) |
| 3 | 364 | 6 | \(1,5,9\) |
| 4 | 1,001 | 8 | \(1,5,9,13\) |
| 5 | 2,002 | 10 | \(1,5,9,13,17\) |
| 6 | 3,003 | 12 | \(1,5,9,13,17,25\) |
| 7 | 3,432 | 16 | \(1,5,9,13,17,25,29\) |

Only the displayed seven-value spectrum admits size fifteen. The search finds a sixteen-point witness there and excludes seventeen. At \(k=1\), two distinct circle centers have at most two common points at a fixed radius, and \(S=\{5\}\) attains balanced size two. A further prescribed eight-value spectrum
\[
 S=\{1,5,9,13,17,25,29,41\}
\]
has exact maximum eighteen. The eight-value statement concerns this specific spectrum.

For the fourteen-value universe the experiments favor consecutive low odd norms at these tested sizes. A large number of representations for individual selected norms did not give a larger balanced pattern within that scope. These finite data provide no asymptotic improvement on the planar construction problem.

## Reproduction

Run \(\texttt{node check\_inverse\_integer\_spectra.js}\) to emit the JSON. The scan rows encode the universe subset as a bitmask, the tested target, decision, number of expanded intersections, and number of row tests. Positive witnesses and the direct successor exclusions are supplied separately for the eight displayed examples. Every matrix entry is computed from the returned coordinates. The state cap raises an error if any final scan remains unresolved.

The companion arithmetic rigidity note explains why a successful configuration with squared-distance differences in one rational direction must lie in a common arithmetic lattice. General positive binary quadratic forms and larger spectra remain possible. This computation uses the square lattice and the displayed spectra.
