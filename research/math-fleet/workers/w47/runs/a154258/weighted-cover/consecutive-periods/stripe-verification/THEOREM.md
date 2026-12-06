# The 41,107 stripes exclude two mixed characteristics

For every input and every assignment of forbidden residues to three exceptional prime characteristics, neither {41,107,181} nor {41,107,541}, together with arbitrarily many regular background fields, covers the admissible Fibonacci shift grid. The conditioning on the regular primes 5 and 11 allows their forbidden residues to range independently, equivalently by an input class modulo 55.

## Finite masks

The respective true Fibonacci state periods are 40,72,90,90. On a phase (h,g) the ordinary and squared indices are 2h+12i and 2g+12j. Fix the binary residues of i,j modulo 2, producing four labels per phase and 64 labels per parity. With this fixed, the field 107 deletes a stripe A in the nine ternary pairs (i,j) modulo 3 and the field 41 deletes a stripe C in the 25 quinary pairs modulo 5. The field 181 or 541 defines a finite relation M between the nine ternary and 25 quinary pairs. The programs enumerate these sets straight from the Fibonacci definitions. The Chinese remainder theorem gives the product parameterization. In particular a possible choice of all regular prime residues can only impose independent restrictions on the odd primary coordinates after fixing the phase.

Let a,b be certified lower bounds on the number of surviving ternary and quinary first-digit pairs. The ternary lower bound comes from the independently checked per-phase 81² lows and the subsequent absolute deletion budget; take the ceiling of nine times the surviving fraction. The quinary lower bound is the per-phase entry of five-primary-certificates/mod55-projections.json for input residue w modulo 55.

If all surviving lifts of a binary label are covered, at least a−|A| surviving ternary pairs must lie outside A. For every such pair u, each of the b surviving quinary pairs lies in C or the neighborhood M(u). Summing over no new assumptions, these same b pairs must lie in the intersection of these unions. Moreover their 5 and 11 residues cannot be the chosen forbidden values. Thus for a label to be fully coverable, either no escaping ternary pair is required, or some subset U outside A of size a−|A| must satisfy

    |V ∩ (C ∪ ⋂_{u∈U} M(u))| ≥ b,

where V is the set allowed by 5,11. The initial pass ignores V and uses the phase minimum over w. Both tests are necessary conditions, with no restriction imposed on other regular choices.

The first binary test upper bounds the number of low binary labels supporting coverage by only the three fixed low fields at the actual signature (3,7,23) and compares against the proved full-signature lower measure. The second explicitly counts the eight low fields on all labels outside the potentially covered set and charges the eight-field tail of dyadic-tail-repair/THEOREM.md. A final restricted prefix search uses its strictly positive 584 threshold for even inputs and 580 for odd inputs.

## Counts

On each parity the 181 variant checks 794047 residue triples before binary signature testing; the 541 variant checks 2373367. The conditioned 55-pass leaves no odd terminal cases. The even 181 variant tests 152460 cases after the first pass, retaining 578 terminal combinations; the 541 variant tests 277145 cases and retains 1641. These reduce to five distinct signature and binary-mask pairs. All five have restricted eight-field floor 584. The increase from dyadic-tail-repair certifies positive surviving mass in all five. No terminal combination remains.

## Replay

Run the following in this directory, using the original pinned W47 inputs at the indicated parent path. The resulting files record every residual case.

```sh
python prepare.py ..
g++ -O3 -std=c++20 -mpopcnt direct-small-triple-fine.cpp -o coarse
g++ -O3 -std=c++20 -mpopcnt direct-triple-mod55.cpp -o refine
./coarse 41 107 181 < triple-bounds.txt > coarse-181.tsv
./refine 41 107 181 coarse-181.tsv mod55-supports.txt < triple-bounds.txt > fine-181.tsv
./coarse 41 107 541 < triple-bounds.txt > coarse-541.tsv
./refine 41 107 541 coarse-541.tsv mod55-supports.txt < triple-bounds.txt > fine-541.tsv
python terminal-binary.py ../dyadic-tail-repair/results.json fine-181.tsv fine-541.tsv
```

The residue frequency comparisons are integer inequalities. The inequalities for the 41/107 stripes extend to arbitrary higher-period regular fields because their covered residues were allowed to be adversarial throughout.
