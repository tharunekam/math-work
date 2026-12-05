# Replaying a closed cubic frontier

The generator checks the inclusive deadlines of a prescribed finite increasing row starting at zero. Its signed-sum bit tables track the exact one- and two-copy collisions at each larger candidate. It requires a unique full-length survivor and checks that the survivor equals the input. The input ratio must lie strictly between zero and one, which forces the first coordinate to zero.

Run from this problem directory in a checkout of the worker branch with Node.js and Lean 4.33.1.

```sh
node emit_unique_frontier.mjs . CertifiedClosedTwelve 667 1331 0,4,7,27,32,93,137,212,355,500,667,864 1800 12000
python3 check_frontier_modules.py --build-dir /tmp/erdos41-closed-twelve CertifiedClosedTwelve
```

The command emits standard Lean code using the proved candidate-cover and off-path certificates. Small dead branches reduce directly in the kernel. Larger branches receive a checked list of admissible children and reference the corresponding dead-subtree lemmas. Every branch differing from the target must be covered at its first discrepancy. The resulting `Erdos41.CertifiedClosedTwelveProof.certificate` gives the exact validated path. The generator also emits `.unique` for all indexed rows. If the input row attains its proposed score at a coordinate, it emits `.attained`, `.sharp`, and `.optimizer` using the kernel-checked triple mask and the general rigidity theorem. The `.frontier.json` manifest records the source modules in dependency order and lists independently compilable lanes.

The final two arguments set the maximum native node count for a direct kernel decision and the approximate computation assigned to an output module. An optional final argument sets the prefix length at which to split independent lanes. Zero emits a single source file. These choices affect replay cost. The candidate test, Lean theorem, and target remain fixed.

For the twelve-term row the native run visits 2,736,691 nodes, including its one full survivor, across 32 third-coordinate prefixes. Its Lean output has 250 modules with these defaults. For a small complete smoke test using 830 nodes, run the following commands.

```sh
node emit_unique_frontier.mjs . ClosedEmitterSmoke 87 256 0,2,9,15,42,65,110,174 35 110 0
python3 check_frontier_modules.py --build-dir /tmp/erdos41-closed-eight ClosedEmitterSmoke
```

Both search and emitted sources are deterministic. The certificate generator is outside Lean's trusted base. The output theorem follows from kernel computation and the previously proved `FrontierCachedSplit.children` and `FrontierUniquePath.of_children` lemmas.
