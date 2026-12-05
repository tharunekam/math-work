# Kernel certificates for the two six-set witnesses

For each displayed row array, `W163.FiniteSix.N19.six` and
`W163.FiniteSix.N31.six` prove that the ten tetrahedra through the least vertex
of every increasing six-tuple below the relevant bound include one on which
the four triple colours have odd parity. These are finite statements about
the explicit colourings defined in the files.

For a sorted triple `a < b < c`, its colour is bit `c-a` of row `b-a`.
The generator expands each signed orbit representative in the input JSON
under all cyclic translations, writes the rows, and checks their interpretation
on every sorted triple. The Lean theorem checks the row arrays directly.
Subtracting the least vertex preserves all triple colours; the generic Lean
proof uses this to reduce the universal ordered statement to a bounded
calculation. That calculation prunes a partial tuple immediately upon finding
an odd tetrahedron. For 31 vertices, 6,032 complete tuples survive the earlier
tests, out of 142,506 anchored candidates. None passes all the even-parity tests.

Run the checked sources and compare the generated witness files to the saved
versions with `LEAN=/path/to/lean ./check_local.sh`. The script expects Lean
4.33.1 at the revision recorded in the three JSON receipts. An optional
argument of 19 or 31 selects one witness. The witness files use `decide +kernel`.
Each final printed axiom report lists `propext`, `Classical.choice` and
`Quot.sound`. The receipts record source digests, return codes, command-line
arguments and elapsed times.
