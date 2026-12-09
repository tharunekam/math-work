# Exact integer-weight upper certificates at 89 and 97

| Largest prime | Prime count | Interval covered | First impossible length | Binary tests | Strict integer leaves |
|---|---:|---:|---:|---:|---:|
| 89 | 24 | 233 | 234 | 404 | 509 |
| 97 | 25 | 257 | 258 | 137 | 242 |

For each cutoff the explicit lower residue vector leaves just 0 and the first impossible length uncovered in the closed interval between those endpoints. Both witnesses are obtained by doubling the first published half-vector for that cutoff and choosing the odd class at 2. These numerical values and witnesses are prior published results of Mario Ziller and John F. Morack, *Algorithmic concepts for the computation of Jacobsthal's function*, arXiv:1611.03310v2, ancillary data blocks n=24 and n=25. [Published residue vectors](https://arxiv.org/src/1611.03310v2/anc/remainders.txt)

The two upper certificates were generated independently on W388. Removing the chosen parity class leaves 117 or 129 consecutive half-indices to cover with odd primes. Each certificate exhausts all 105 small-prime cases and all succeeding binary branches. At every leaf an explicit nonnegative integral weighting of the remaining sites has greater mass than the sum of the best admissible class weights, making that branch infeasible. The margins at 89 range from 1 to 41. At 97 they range from 1 to 48.

Run `python3 verify.py` for the source-independent integer replay. It regenerates the primes, checks both lower endpoints in each vector, recomputes every allowed residue capacity and checks every branch and every recorded count. The certificate identities are stored in certificates.json. The JavaScript replay on immutable inputs is complete. The separately staged Lean run at 83 illustrates how the method transports to the registered supremum. No Lean acceptance is claimed here for the new two cutoffs.