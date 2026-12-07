# The unique lowest-cost insertion below 298

In the archived 2,049-mark horizon-eleven ruler, 202 is the unique missing natural number below 298 that can be inserted by deleting exactly 50 old marks. Each of the other 289 candidates requires at least 51 deletions. The bound concerns this fixed ruler.

The original certificate contains 50 collisions with mutually disjoint old supports for each of the 290 candidates. The [additional rows](extra-row.csv) give one more such collision for each candidate other than 202. Each old deletion can remove at most one collision in a disjoint family. At 202, the archived 50 deletions leave 2,000 marks after insertion, with 2,001,000 distinct unordered pair sums including doubles.

## Reproduce the computation

From this directory, run the following with Python 3. The default verification uses the standard library. The second command also replays the original row-selection algorithm and requires NumPy.

```sh
python3 verify.py
python3 verify.py --regenerate
```

Both commands print the [recorded result](check.json). They use the parent directory's original marks, first 50 collision rows per candidate, and exact deletion witness for 202. The checker tests the extra rows against the literal table in the Lean source.

## Reproduce the proposed Lean proof

[The offline interface patch](table-interface.patch) applies to the two archived files in the finite-certificate directory. In a disposable copy of that directory, with the prior certificate dependencies available on the Lean import path, run the following. Here `packet` is the absolute path to this package.

```sh
git apply --check "$packet/table-interface.patch"
git apply "$packet/table-interface.patch"
cp "$packet/H11InsertionUnique.lean" "$packet/H11UniqueMinimum.lean" .
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean -o H11InsertionPacking.olean H11InsertionPacking.lean
lean -o H11InsertionLower.olean H11InsertionLower.lean
lean -o H11InsertionUpper.olean H11InsertionUpper.lean
lean -o H11InsertionUnique.olean H11InsertionUnique.lean
lean -o H11UniqueMinimum.olean H11UniqueMinimum.lean
```

The patch exposes the first 50 checked rows and adds their common-label argument for a 51st row. [H11InsertionUnique.lean](H11InsertionUnique.lean) checks the 289 extra rows. [H11UniqueMinimum.lean](H11UniqueMinimum.lean) combines that lower bound with the existing 50-deletion repair. The computational certificate and patch application were checked. Kernel verification of these two additional declarations is pending.
