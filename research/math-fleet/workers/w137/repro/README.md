# Independent replay of the Erdős 107 H3 certificate

Run `python3 /path/to/repro/replay.py /path/to/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R1.H3.lean`. The script requires Python 3 and its standard library. It reads the Lean file directly and prints a JSON receipt. Compare `proof_sha256` with `replay.json` to identify the source that produced the archived receipt.

The script reconstructs the clauses from the submitted integers. It generates the geometric premises for the specified signs on 16 ordered points, checks every initial clause against those premises, and independently searches each stored group of references for a unit-propagation sequence. On each learned row it then replays the selected sequence, checks that every reason is earlier than the conclusion, and requires the final reason to yield a contradiction. The final derived clause is empty.

The 6,120 learned rows share 2,040 groups of candidate premises. Each group is stored as an Elias–Fano encoded set with a dictionary for repeated pairs. A group may contain references unnecessary for a given row. The replay checks the actual unit implications before accepting the row.

The canonical Lean target and allowed axioms are checked separately in the official checker workflow. This replay explains and tests the finite certificate.
