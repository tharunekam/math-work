# The twenty-second primorial and the residue-covering function at 79

The finite theorem `Wheel79.exact_cut` proves that 199 sites can be covered and that 200 cannot. The registered transport is `Erdos687.Y 79 = 199`. Its numerical value was previously computed in the Jacobsthal literature. Mario Ziller and John F. Morack give it in *Algorithmic concepts for the computation of Jacobsthal's function* (arXiv:1611.03310v2) and publish all maximizing half-intervals in [remainders.txt](https://arxiv.org/src/1611.03310v2/anc/remainders.txt). The first sequence in their block for n=22 supplies the positive witness here. The integer upper certificate was generated independently for this worker.

## The lower witness

Select the odd class at 2. For each odd prime through 79 assign twice its published half-index residue, reduced modulo that prime. All integers 1 through 199 are hit. Both 0 and 200 survive these 22 chosen classes. `lower.json` contains all the residues, and `Lower79.lean` proves the covering with an elementary finite primality predicate.

## The upper certificate

Every single class mod 2 leaves exactly 100 sites of the opposite parity in 200 consecutive positions. On those sites each class for an odd prime induces a single residue class among indices 1 through 100. `Parity79.lean` proves the reduction with the correct shift for either parity.

The file `weights.json` has 105 roots, one for every class choice for 3, 5 and 7. Each internal node tests whether the chosen residue for one further prime p equals r. If it does, delete the sites in the chosen class and remove p from the remaining prime supply. In the other branch p remains available but r is forbidden. The 102 tests beyond the three initial primes lead to 207 leaves, with at most six binary decisions below a root.

A leaf assigns a nonnegative integer weight to every site still unhit, in increasing order. For each available prime take the greatest weight among its permitted classes. If all sites could be hit, the total weight would be at most the sum of these greatest class weights. In every leaf the total exceeds the bound, with margins ranging from 1 to 79. There are 8,649 positive weights. The certificate SHA-256 is `9bf85af3756c39e2761b15ef7f4290339ac8eebf97bca3c0dc442a8ce2b1e6be`.

## Verification

Run `python3 replay.py` for the integer certificate. Only the Python standard library is required. Two independent implementations agreed on all cases and on the positive witness. Some supporting bounds in the generator use a packed integer whose base exceeds the total mass, so each base digit stores an exact residue-class weight with no carries. Larger exceptional digits in forbidden residues are handled by a separate checked lemma.

The canonical transport in `Canonical79.lean` uses `Green46.IsCoveredByResidues` and the supremum definition of `Erdos687.Y` in the pinned FormalConjectures module. To replay everything with the original target, build `FormalConjectures.ErdosProblems.«687»` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Under that project's `lake env`, run `python3 stock-replay.py --lean /absolute/path/to/lean --out /absolute/empty/output --canonical`. The script retains commands, complete diagnostics, exit statuses, and source and object digests for every proof module. The pure finite result can be rebuilt with the same script and toolchain by omitting `--canonical`.

The exact-size certificate concerns the value at 79. The asymptotic question in Erdős 687(i) remains open on this worker.

The original 105 branch audits, universal dispatch and final 199/200 theorem are in `finite-native-complete.json`. A second build regenerated all branch sources independently from the integer certificate, rebuilt all five generic and arithmetic helpers, checked every branch against its previously accepted source and object, then rebuilt the universal dispatcher and exact finite theorem. Both final declarations report only `propext` and `Quot.sound`. The second-build transcript is `clean-link-receipt.json`. Recompiling the first branch from source a second time was interrupted by the executor before diagnostics. The accepted original branch transcript is preserved in full. The registered FormalConjectures transport has its own full-import gate in [run 47854785554](https://github.com/tharunekam/math-work/actions/runs/47854785554).
