# Direct replay of the unrestricted instance

With none of the seven fixed signs, the encoder emits exactly 35,744 clauses on 1,040 variables. The full LRAT proof is 277,553,511 bytes, SHA-256 `5afb8b45306017953385fa5a49cf2566d073636b736ff0bc4876a8f24e71fab7`. The independent C checker processed 1,130,489 additions, verified the empty clause and exited zero. The CNF SHA-256 is `33cb87766771a5b0c4ac359467623e584697e9ce55ad2a31c8ea3a5aeeb7be48`.

To reproduce from this directory, run `python3 replay.py ../geometric_cnf.py /path/to/cadical /path/to/lrat-check` with the versions in the README. Omitting the sign indices selects the unrestricted problem. The two one-sign receipts give an additional proof by exhaustive cases.
