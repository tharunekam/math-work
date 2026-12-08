# Four-term progressions in one-point extensions of the archived Erdős 142 boards

Each of the 1,154 archived 40-point boards in `[0,90)` is inclusion-maximal among subsets containing no four-term arithmetic progression of positive difference. Reflection by `i ↦ 89 − i` gives 1,154 more distinct boards. Every one of their 115,400 one-point extensions contains between 1 and 15 progressions. Exactly 824 extensions contain a unique progression.

The source is `research/math-fleet/workers/w382/native/forty-attainers` at math-work commit `3021e378cac007878a45208550340837f48b77c9`. The three Lean data files contain 890 boards with half-populations 21 and 19, 247 with 22 and 18, and 17 with 23 and 17. The checker reads the chunks referenced by each Lean list definition and checks both the source hashes and the archived hash of the sorted board integers.

For every board in both orientations, the script checks its populations and absence of four-term progressions. It checks that reflecting the missing positions gives exactly the missing positions of the reflected board. For each missing position it counts progressions in the enlarged board by enumerating all valid starts and positive differences through that position. An independent bit-shift intersection counts progressions across all starts and differences. The script requires the two counts to agree for every extension.

To reconstruct a blocking witness, choose the smallest pair `(a,d)` in lexicographic order giving an included progression `a, a+d, a+2d, a+3d`. The certificate digest covers ASCII rows `word p a d\n` ordered by left population of the original board, original board integer, direct before reflected orientation, and missing position.

## Replay

From the root of a checkout of tharunekam/math-work containing the evidence commit, use Python 3.10 or later. The source commit must be available in the local Git object database.

```sh
archive=$(mktemp -d)
source_commit=3021e378cac007878a45208550340837f48b77c9
source_dir=research/math-fleet/workers/w382/native/forty-attainers
evidence=verification/erdos142-forty-witness-extensions
for name in inventory.json Boards21.lean Boards22.lean Boards23.lean
do
    git show "$source_commit:$source_dir/$name" > "$archive/$name" || exit 1
done
python3 "$evidence/check_extensions.py" "$archive" > "$archive/extensions.json" &&
    cmp "$evidence/extensions.json" "$archive/extensions.json"
```

The original run used Python 3.12.16 and exited 0. Its output has SHA-256 `c1a169f95f047825ac97d0de2fa112eb517727052f53a172c909439a25f0889d`. Both this finite maximality check and the archived native enumeration are computational evidence. A general upper bound of 40 would also require a proof that the archive covers all unbalanced 40-point progression-free boards. Any 41-point board has an unbalanced 40-point subset. Delete a point from the smaller half if it is occupied, or any point if one half is empty. Every subset of a progression-free board is progression-free.
