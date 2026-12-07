# Perfect rank-five sections one weight below the three forced endpoints

Suppose the regular ternary model has a rank-five section of weight \(48\) whose short set lies inside a perfect eleven-cap. The [ten-short exclusion](RANK-FIVE-TEN-SHORT-EXCLUSION.md) gives at least eleven shorts, so the set equals this cap. The section has no full host, 52 host line intersections and 57 point intersections. The arguments below concern this case. Complete extensions of size 16 or 17 belong to the other weight-48 cases. [Complete-cap bound](RANK-FIVE-CAP-EXTENSION.md)

More generally, for weight \(51-d\) and a perfect eleven-cap, let \(m\) count omitted secants and \(p\) count passants among the replacement lines. There are \(55-d\) host lines in the section, hence \(m-d\) replacements. They cover \(3(m-d)+p\) ordinary points among the \(2m\) cells of the omitted secants. Thus \(d\le m\le3d\), \(p\le3d-m\). Exactly \(3d-m\) hosts see no interior short: this counts the \(p\) passants and the ordinary point-intersection hosts on the unused cells.

The exhaustive increasing-tuple search enumerates all legal candidate lines at \(d=3\), checking disjoint ordinary cells and the omitted label count, and all missing supersets. It recorded the following 74,415 labeled local incidence packings. [Source](audit-perfect-weights.cpp) · [Detailed degree and weight table](weight-48-perfect.csv)

| Omitted secants | Tangents | Passants | Packings |
|---:|---:|---:|---:|
| 3 | 0 | 0 | 26,235 |
| 4 | 1 | 0 | 17,160 |
| 4 | 0 | 1 | 825 |
| 5 | 2 | 0 | 4,455 |
| 5 | 1 | 1 | 990 |
| 6 | 2 | 1 | 24,750 |

All possibilities with seven, eight or nine omitted secants were exhausted with zero packings. If \(m=3\), the only way to have omitted degree three at a cap point is for all three missing edges to form a star, affecting just its center. At \(m=4,5,6\), the maximum omitted degree is two. The internal degree \(10-\delta_i+t_i\) at vertex \(i\), with \(t_i\) its tangent count, is bounded by \(1+3w_i\). Thus all eleven internal weights are at least two, at most one can be two, and that exception is confined to the three-edge star.

For any exterior short \(x\), its \(1+3w_x\) hosts have distinct interior short neighbors across hosts. Hence \(1+3w_x+e_x-z_x\le11\), where \(e_x\) counts incident two-interior-short hosts and \(z_x\) incident zero-interior-short hosts. At most six zero-interior hosts exist, so \(w_x\le5\). Any two weight-five points would each require at least five of these six hosts, forcing them to share at least four hosts, contrary to uniqueness of a host on a pair. Thus at most one weight-five exterior point occurs.

Run `g++ -std=c++20 -O3 audit-perfect-weights.cpp -o /tmp/w102-perfect-weights`, then `/tmp/w102-perfect-weights 3 9`. The four endpoint defects are \(d=0,1,2,3\). The \(d=2\) search can be compared with the [independent sparse witness enumeration](RANK-FIVE-WEIGHT-49-PACKINGS.md).
