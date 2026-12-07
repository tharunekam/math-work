# Nine pairs force a strict loss for any common affine choice of physical halves

Use the ten sharp original generators 28, 29, 30, 31, 38, 39, 40, 41, 593 and 599 in the U2 price cone of the original twelve-site target 22526. Add physical generator 45 and just one further generator j from the table. No joint probability law on the twelve boxed half choices can give expected unordered energy at most 1/50 at all of the displayed test weighting presentations when its choices are interpolated affinely. In fact, the worst presentation is strictly above **(1+1/n²)/50**, with n as listed.

| Other generator j | n | Distinct physical test capacities |
|---:|---:|---:|
| 219 | 201 | 31 |
| 269 | 147 | 32 |
| 294 | 147 | 32 |
| 748 | 241 | 33 |
| 862 | 181 | 34 |
| 885 | 235 | 32 |
| 887 | 341 | 32 |
| 894 | 196 | 32 |
| 896 | 193 | 32 |

Each individual physical capacity has an explicitly enumerated half meeting 1/50. There are exactly 22 pointwise sharp capacities in each row. Every other capacity in that row has an independently verified strictly sparse half. Thus these are obstructions to using a common affine prescription on each twelve-generator hull. They apply to deterministic choices, common randomization, and arbitrary correlations between the choices.

For each pair the replayer constructs the true boxed half endpoints from the original graph weights. Random mass exchanges replace arbitrary choices by endpoint draws preserving means while weakly lowering self costs and keeping all polarized mixed expectations. At pure sharp inputs, near-optimality bounds the probability of an endpoint outside the exact minimizer set. The physical pair midpoints similarly bound violations of the mandatory sharp-pair constraints. Their union bound leaves one of the 160 exhaustively enumerated compatible sharp tables. The exact weighted inequality in each packet gives a separating scalar on every such table, allowing every possible endpoint at the two remaining inputs. Samples at affine parameter 1/n bound the necessary mixed expectations. The resulting rational lower bound exceeds the rational upper bound for any law whose expected costs were all at most (1+1/n²)/50. This is the same finite-probability argument as the original three-extra-generator result; each row here has its own independently checked scalar and needs just two extra generators. [Complete argument, endpoint reduction and original three-generator obstruction](https://github.com/tharunekam/math-work/commit/79337aa78cb3ea15d7bc21fb0011a77d58cee414)

Run `python verify_pair_law_frontier.py`. The receipt preserves all nine rational inequalities, test presentations, geometric vertex indices and hashes of the independently reconstructed optimizing halves. The original verifier retains the same output on its previous default packet.
