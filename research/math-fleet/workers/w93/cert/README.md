# Erdős 107 finite H3 SAT certificate

The compressed file `H3.lrat.gz` certifies unsatisfiability of the 35,751-clause, 1,040-variable formula emitted by the sibling file `../geometric_cnf.py` at math-work commit `d8c303388b719337281c98e2fa5e75abfe02b9dc`. All input IDs and literals in the archive use that generator’s original numbering.

CaDiCaL 2.1.2, in stable mode with chronological backtracking disabled, was run on the same clause sequence after a Python `random.Random(19)` variable permutation. The result was translated back, trimmed to the dependencies of the final empty clause, and checked against the original input. Its 3,960 learned RUP clauses use 92,837 positive antecedent references and 4,908 distinct original clauses. The independent C `lrat-check` from `marijnheule/drat-trim` also returned VERIFIED. The uncompressed LRAT SHA-256 is `ce1761ce58e4a617f0786d5e21baa8de8ae5cc034140d11960e3422d403e92f8`.

The same compressed bytes can also be recovered with `base64 -d H3.lrat.gz.b64 > H3.lrat.gz`. Its compressed SHA-256 is `1ffdc7355319a9c1d6dab3342c5c65509285f553d5ece5c41630eec094015caf`.

For a replay from this directory, run the following commands with Python 3 and lrat-check installed.

```sh
python3 ../geometric_cnf.py > original.cnf
gzip -dc H3.lrat.gz > checked.lrat
lrat-check original.cnf checked.lrat
```

To reproduce the certificate for the same CaDiCaL build, run `python3 build_certificate.py rebuilt.lrat.gz --cadical /path/to/cadical`. The generator checks the uncompressed digest before writing. These checks certify the Boolean formula. The Lean theorem and the link from its hypotheses to the formula have separate verification records.
