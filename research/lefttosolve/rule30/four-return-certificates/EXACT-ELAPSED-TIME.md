# Exact elapsed-time reachability for controlled Rule 30 maps

For every width from two through seven, every map satisfying the Pascal derivative equations at clock time $t$ occurs after **exactly $t$ updates** once $t$ exceeds the sufficient threshold in the table. A control program specifies western inputs shared by every initial state of the strip. This is a theorem about a map on all $2^w$ starting states. The single-seed center-frequency problem has different initial and boundary data.

| Width | Maximum four-tick blocks sufficient to represent any element at residue zero | Odd-length identity in blocks | Other identity length | Sufficient actual clock time |
|---:|---:|---:|---:|---:|
| 2 | 4 | 1 | 1 | 16 |
| 3 | 15 | 1 | 1 | 60 |
| 4 | 264 | 1 | 1 | 1,056 |
| 5 | 19,540 | 1,681 | 2 | 84,880 |
| 6 | 394,228 | 66,013 | 2 | 1,840,960 |
| 7 | 61,169,858 | 12,334,397 | 4 | 392,692,184 |

At any fixed residue $r$ modulo four, composing the complete group of four-tick programs with one chosen $r$-tick program already gives as many maps as allowed by the Pascal equations. It therefore suffices to represent each group element using the same prescribed number of four-tick blocks. The previous certificate gives stabilizers of successive states. For each orbit at each level we use shortest path lengths with edge weights equal to the lengths of explicit positive programs for a generator and its inverse. A path taking the base point to its specified image supplies a coset representative. Inducting down the stabilizers and adding the largest path lengths yields the representation bound in the table. [Control group and Pascal upper bound](EXACT-CONTROL-MAPS.md)

An inverse of a nonidentity permutation of order $o$ is furnished by repeating its positive program $o-1$ times. The order is a power of two, so inversion preserves parity of this representation length. The checker evaluates straight-line programs by their permutation and their positive lengths. It then finds an odd-length identity using a four-tick input and inverses of the certified generators. Repeating a second physical input gives an identity of power-of-two length. If the lengths are $a,b$, their greatest common divisor is one. Every integer at least $(a-1)(b-1)$ is a nonnegative combination of $a,b$. Appending the resulting identity program after any representative obtains all sufficiently large elapsed times. The table gives sufficient lengths and makes no minimality assertion.

Run `node exact-clock-control.js physical-control-generator-words.json` to reproduce every entry and the compact words for the identities. The physical transitions of each four-tick atom are evaluated on every starting state. The supplied straight-line presentation stays finite even when the represented physical program contains millions of ticks.
