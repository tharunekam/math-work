# OEIS A350417 vertical checks at widths 34 through 38

Lean 4.33.1 checks five exact Boolean evaluations using `decide +kernel`. Each theorem starts the stock-sensitive `Avail.check` enumeration with width n, fuel n+1, time 0, free width n, available mask 2^n−2, and calendar 0. The target height is the first integer row above the published height after subtracting the full-width square. The ordered approval lists use pairs of a start time and a binary mask of side lengths. The five lists contain 3, 7, 1, 0 and 0 traces respectively.

The source problem and geometric and enumeration soundness theorems belong to the larger formalization. The five statements here certify its numerical evaluations. A complete proof of the table additionally needs the other widths, horizontal layout checks, and the composition with the source geometry.

## Replay

Extract these files into one directory, make Lean 4.33.1 available on PATH, and run the following commands from that directory.

```sh
export LEAN_PATH="$PWD"
lean --root=. -o A350417PackedEngine.olean A350417PackedEngine.lean
lean --root=. -o AvailKernel.olean AvailKernel.lean
lean --root=. -o A350417HighChecks.olean A350417HighChecks.lean
```

The final command should print the same five axiom audit lines as A350417HighChecks.log. The inputs file records source digests of the external checked approval list and frozen terminal schedule data. Every entry in each nonempty list was compared with both data sources before the numerical checks. The individual and combined runtime measurements in high-results.json include Lean startup.
