# A refutation using only chain constraints

Fix the seven orientations of the registered 16-point H1 case. For any coloring of increasing triples, at least one of the following occurs: a positive five-point chain, a negative six-point chain, positive and negative four-point chains with common endpoints, or a negative five-point chain and a positive three-point chain with common endpoints. Each chain requires the specified color only on its consecutive triples.

The certificate verifies this disjunction without using any of the 14,560 packet clauses. To see why this suffices, suppose all four alternatives fail. Interpret the endpoint flags by the existence of the specified chains. Each of the 21,191 remaining clauses then holds. The LRAT proof derives the empty clause from those clauses in 16,237 additions. The independent checker verified this derivation against the original seven orientations.

The packet hypothesis still has a role when this conclusion is used in H1. It turns a positive five-point chain or negative six-point chain into the corresponding monochromatic set. Those branches contradict the registered exclusions. The endpoint alternatives then give the exact conclusion of H1.

To replay, first generate the DIMACS file for the remaining clauses from `geometric_cnf.py` by dropping every row whose constructor is `packet`. Decompress `certificate.lrat.gz` and run the standard `lrat-check` on the DIMACS file and uncompressed trace. To regenerate and check a fresh trace, run `python3 prove.py geometric_cnf.py /path/to/cadical /path/to/lrat-check rebuilt.lrat.gz`. The exact hashes, solver options, exit statuses and checker output are in `receipt.json`. This larger refutation is independent evidence about the assumptions used by the finite argument.
