# Short implications under the H2 unit signs

Conditioning the 832 admissible six-point colorings on the fixed H2 signs produces two additional unit clauses and 827 binary clauses. For each clause, the generator refuted its negation using only the original geometric clauses on the same six vertices. The independent C LRAT checker accepted all 829 refutations with 2,591 antecedent references in total.

The full set of redundant clauses increased the conflicts in the unsplit CaDiCaL search from 10,186 to 11,282. The 500 clauses with fewer than four antecedents reduced that count to 9,985. These measurements use the same input ordering and solver options. The four submitted sign cases retain their separately checked original certificates.

Run `python3 verify_conditioned.py /path/to/lrat-check` for the independent verification and `python3 conditioned.py /path/to/cadical` for the measurements. The reference solver is CaDiCaL 2.1.2. The checked implications and their antecedents are deterministically reconstructed from `patterns.py` and the original `cert/geometric_cnf.py`.
