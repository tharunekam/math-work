# Signed weights on finite square packings

The canonical tile is the union of the horizontal and vertical arms in `OMA.S_oeis_a214294.vCells`. Give a cell in row class (r) the sign +1 in an even column and −1 in an odd column. For every translated tile with anchor ((i,j)), the signed sum in **each** of the three row classes is ((-1)^j). Transposing the board gives ((-1)^i) in each column class. The differences of the three signed sums therefore vanish on every tile.

The general coloring theorem and the computer-assisted upper bound are due to [lania980, revision 8d97b0a](https://gist.github.com/lania980/5d7f0c854a4a585601c2e650139cd072/8d97b0a90ad3ee2b2d66776a613508d090fcb2b9). The Lean modules here apply the integer signed sums directly to the canonical finite `IsPacking` predicate. They give the row and column counts for the actual set of holes. The compiler and axiom reports for this checkpoint are tracked in [run 47998329056](https://github.com/tharunekam/math-work/actions/runs/47998329056).

## Exact scope of the finite replay

Put `b = (n % 2) * (n % 3)`. Along either axis the signed counts are `k + [r < b]` for the three residues. If there are `h` holes and `O` holes in odd lines, summing gives `h - 2 O = 3 k + b`. In `joint_profiles.py` each residue's unsigned counts are the positive and negative parts of the specified signed count plus the same nonnegative integer. Exhausting the three nonnegative integers up to the hole budget gives all six-bin marginals.

For each pair of marginals, match the row-profile and column-profile tokens. The two labels of a matched token fix one row class and one column class modulo six by the Chinese remainder theorem. Each joint class has at least nine cells on the smallest admissible boards, while at most six tokens can request it. This constructs a hole set with the prescribed two marginals. The script independently recounts the cells and both marginals. Larger admissible boards with the same phase also have at least nine cells per joint class.

The replay constructed 6,955 profile pairs for ten and eleven holes. Across these sets it recounted 73,734 cells. These are sets of potential holes. Extending a set to a packing requires the geometric and disjointness conditions, including the corner and edge obstructions in the cited source. Run `python3 joint_profiles.py` to reproduce the cases.
