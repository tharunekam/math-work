# Retained rows given by bounded-width DNF formulas

Suppose every retained directional row is a union of subcubes, each specified by at most \(k\) literals. Allow any number of terms, including zero, and allow a zero-width term for a constant-true row. In every square-free cube, only \((2k+1)2^k\) directions can be nonempty. In particular, for fixed \(k\) the unrestricted dimension contributes no more than a finite stabilization of the maximum average degree in this class.

Choose one satisfiable term from each of the \(m\) nonempty rows and retain only the edges from these chosen terms. Let \(D(x)\) now count the selected terms true at \(x\). For every active pair \(i,j\), at least one term must fix the bit belonging to the other direction. Otherwise both opposite edges survive and complete the square. Each active term has at most \(k\) literals, so \(\binom D2\le kD\) and \(D\le2k+1\). Each selected term holds with probability at least \(2^{-k}\). Averaging gives \(m2^{-k}\le2k+1\).

One can strengthen the implicit bound on \(m\) by applying *subcube_rows.md* to the selected terms on the \(m\) active directions, freezing all other bits first and then averaging. This gives \(m2^{-k}\le h+(m+1-2^h)2^{-h}\) with \(h=\lfloor\log_2(m+1)\rfloor\). A depth-\((k+1)\) decision tree attains \(2^{k+1}-1\) nonempty rows with width at most \(k\).

For stabilization, freeze the coordinates outside all nonempty directions. A restricted row is still a width-\(k\) DNF. The graph's average degree is the average over the finite-dimensional slices. Conversely one can repeat a slice on parallel facets in higher dimensions, leaving the other directions empty. Consequently the maximum average degree for \(n\ge (2k+1)2^k\) equals the finite maximum in that one dimension.

## Width one

Every row is a disjunction of individual literals. In this case the exact maximum average degree is \(1\) for \(n=1\), \(3/2\) for \(n=2\), and \(9/4\) for every \(n\ge3\).

To see why only three directions can be nonempty, suppose four are nonempty. Choose one literal from each of the four rows. If a row is constantly true, restrict it to a literal in another coordinate. Each selected row \(i\) now names one target \(a_i\ne i\) and one value of its bit. For any two selected directions \(i,j\), at least one of three conditions must hold. The row \(i\) names \(j\), the row \(j\) names \(i\), or the rows name the same third bit with opposite values. If all three fail, set their named outside coordinates to the compatible required values to form a full square.

No target can be named by more than two rows. Two rows naming the same target with the same value already violate the preceding test. Among the six unordered pairs of four rows, the first two alternatives can cover at most four pairs in total, one per directed choice. The last can cover at most two pairs, since the two-row groups naming a common target are disjoint. Equality everywhere would be necessary. It would require two distinct targets each named twice, with both targets among the four and all four arrows covering distinct unordered pairs. Each target, as a row, must name the other target. These reciprocal arrows cover the same unordered pair, a contradiction.

If there are three or fewer active directions, use at most three directions including all active ones and freeze all other bits. A square-free three-cube has at most nine edges by summing its six four-cycle inequalities; every edge belongs to two of those faces. In dimension three take the missing sites in directions zero, one and two to be respectively the conjunctions \((x_1,x_2)=(0,0)\), \((x_0,x_2)=(0,1)\), and \((x_0,x_1)=(1,1)\). The retained rows are disjunctions of two literals. Every face has three edges, so the bound is attained. Repetition on parallel three-cubes works in every larger dimension. For \(n=2\) a three-edge path attains the bound, and for \(n=1\) the single edge does.

The script *bounded_width_rows.py* independently excludes all 38,416 single-literal choices for four nonempty rows, allowing up to four additional coordinates as targets. It checks the complete three-dimensional witness directly.
