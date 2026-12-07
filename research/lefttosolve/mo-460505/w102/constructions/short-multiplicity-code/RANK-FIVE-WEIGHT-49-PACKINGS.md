# The three possibilities for a rank-five section of weight 49

The [cap extension bound](RANK-FIVE-CAP-EXTENSION.md) forces eleven shorts forming the projectively unique perfect eleven-cap, no contained host, 53 host line intersections, and 56 host point intersections. Each of the 110 ordinary points is on a unique secant of the eleven-cap. Write \(m\) for the number of its 55 secants omitted as host intersections. The other \(m-2\) line intersections are tangents (one short) or passants (zero shorts). They use disjoint ordinary points and must lie among the \(2m\) ordinary points on the omitted secants. Thus \(2\le m\le6\). Once these lines are known, the remaining ordinary points must each be covered by one point-intersection host.

| Omitted secants \(m\) | Tangents | Passants | Labeled packings | Hosts with no interior short | Max. number of exterior weight-four shorts |
|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 1,485 | 4 | 6 |
| 3 | 1 | 0 | 330 | 3 | 3 |
| 5 | 2 | 1 | 495 | 1 | 0 |

The counts label the fixed cap and its ambient projective points. They count a choice of omitted secants and the unordered set of replacement lines. They do not assert that the resulting plane intersections can all be extended to an ambient model. There are no packings at \(m=4\) or 6.

## Two exhaustive computations

Both programs generate the 121 projective points, 1,210 lines and 55 secants from the coordinates in [the perfect-section note](RANK-FIVE-PERFECT-SECTION.md). Each of the 330 tangents uses three points on different secants; each of the 825 passants uses four. A chosen family is admissible exactly when its ordinary cells are disjoint and the secants indexing those cells are all omitted.

The Python search checks pairs directly. For three lines at most five labels cover at least nine cells, so some pair of lines must share two labels. For four lines all are tangents and all twelve cells must be paired with their partners on the same secant. It follows the required partner of an exposed cell and also allows closed intermediate components. It completes undersized omitted sets by choosing any additional labels. [Python source](verify-perfect-section-replacements.py)

The independent C++ search simply enumerates increasing index tuples for the replacement lines. It prunes repeated ordinary cells, unions of labels already larger than \(m\), and excess passants. At each leaf it explicitly chooses every eligible omitted superset. It records the missing secant degrees \(\delta_i\) and incident tangent counts \(t_i\) of all eleven cap points. [C++ source](audit-section-replacements.cpp)

Both programs ran locally to exit zero. Their counts by \(m\) agree. The C++ results subdivide the 1,485 choices at \(m=2\) into 990 disjoint edge pairs and 495 adjacent ones. All three missing edges at \(m=3\) form a matching, as do all five at \(m=5\). The internal line degree of a cap point is \(10-\delta_i+t_i\). Its total host degree \(1+3w_i\) is at least this large. Thus every interior weight is at least three. At \(m=3,5\), summing the pointwise rounded lower bounds already requires interior weight at least 34.

An exterior short \(x\) has distinct paired internal shorts across all its incident hosts. Write \(e_x\) for the number containing two interior shorts and \(z_x\) for the number containing none. The internal neighbors number \(1+3w_x+e_x-z_x\le11\). All exterior weights are at most four; a weight-four point needs at least two hosts counted in \(z_x\). A pair of those hosts shares at most one short point, since otherwise the line through them contains an ordinary point of host degree one. There are respectively 4, 3 and 1 zero-interior hosts, giving the final column of the table.

## Reproduce

```sh
python3 verify-perfect-section-replacements.py
g++ -std=c++20 -O2 -Wall -Wextra -pedantic audit-section-replacements.cpp -o /tmp/w102-rank5-replacements
/tmp/w102-rank5-replacements
```

The C++ output was:

```csv
missing,passants,largest_omitted_degree,largest_net_deficit,minimum_total_weight,packings
2,0,1,1,33,990
2,0,2,2,33,495
3,0,1,1,34,330
5,1,1,1,34,495
```
