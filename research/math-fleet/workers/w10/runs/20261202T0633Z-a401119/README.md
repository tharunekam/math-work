# Counting power-map orbits in dimension 24

For even $n\ge 12$, OEIS A401119 predicts the number of Frobenius orbits of permutation exponents $d$ on the field of $2^n$ elements whose differential uniformity is four. Its prediction at $n=24$ is one. The b-file available on December 2, 2026 ended at $n=21$. Dimension 24 is the first unlisted multiple of eight. It suffices to find a second orbit there to refute the conjecture. The exhaustive subfield and full-field certificates give **$a(24)=1$**. The all-even-dimensions conjecture remains open.

## Why the checks cover their stated scope

Put $q=2^{24}$, $M=q-1$, and work with $1\le d<M$, $\gcd(d,M)=1$. For nonzero $a$, substitution $x=au$ transforms $(x+a)^d+x^d=b$ into $(u+1)^d+u^d=b/a^d$. Consequently only the derivative at increment one has to be counted. The pairing $u,u+1$ gives equal derivative values. Three distinct pairs in one fiber rule out differential uniformity four. The restriction to the four-element subfield has derivative identically one for any permutation exponent, since $d\bmod 3$ is one or two. Every surviving exponent therefore has uniformity at least four.

The binary fields of degrees 8 and 12 embed in the field of degree 24. A six-point collision in either subfield is also a collision in the larger field. Coprime exponents induce permutation powers in both subfields. Reducing the exponent modulo $2^8-1$ and $2^{12}-1$ suffices for the restrictions. The two complete small-field scans leave 8 residues modulo 255 and 36 residues modulo 4095. Their compatibility repeats modulo $\mathrm{lcm}(255,4095)=69615$. This produces 17,280 candidate exponents after testing coprimality to $M$.

The map $d\mapsto 2d\bmod M$ squares every output of the derivative, preserving the entire fiber histogram. Replacing $d$ by its multiplicative inverse modulo $M$ also preserves differential uniformity. Indeed, swapping the coordinates on the graph of a bijection interchanges its input and output differences. Difference counts at a nonzero input are transported to increment one by the scaling above. A zero output difference is impossible for a permutation and nonzero input. Together these operations leave 361 equivalence classes. The original OEIS counts Frobenius orbits alone. A survivor and its inverse must therefore be separated unless they are in one Frobenius orbit.

We used polynomial-basis arithmetic. In each dimension the C++ search picks the first monic binary modulus for which multiplication by $X$ visits every nonzero residue and returns to one. This also proves that the quotient is a field. Every failure retained as a full-field certificate is re-evaluated by carryless polynomial arithmetic. The independent Python verifier proves irreducibility by Frobenius and polynomial gcd tests and verifies the multiplicative order of $X$ by prime divisors of $q-1$. It recomputes the two smaller-field screens, the surviving lifts, and all distinct orbit representatives. For each reported rejection it checks all six distinct inputs without a full-field logarithm table.

## Exact baseline

For $F(0)=0$ and $F(x)=1/x$ otherwise, the two inputs zero and one produce one. All remaining inputs yield $1/(x^2+x)$. The additive map $x\mapsto x^2+x$ has kernel $\{0,1\}$. Every nonempty fiber has two points. The value one is attained on the two nontrivial elements of the four-element subfield, so its derivative fiber has four points. The counts of fibers of sizes zero, two and four are $q/2+1,q/2-2,1$, respectively. The inverse is its own inverse exponent, and its Frobenius orbit has size 24. The C++ full-field scan reproduced these counts exactly.

## Reproduction

From this directory, using a C++20 compiler and Python 3.10 or later:

```bash
g++ -O3 -std=c++20 -Wall -Wextra -Werror probe.cpp -o probe
./probe > structured.log
python verify.py structured.log
./probe all-residual > residual.log
python verify.py residual.log
```

The structured mode tests every surviving equivalence class containing either a signed binary weight at most four or an exponent congruent to one modulo $2^k-1$ for at least one $k\in\{6,8,12\}$. Only the inverse class remains after the subfield filters in that family. Deterministic counts for this scope are in `structured-review.json`.

The `all-residual` mode checks each of the 361 surviving equivalence classes in the degree-24 field. Its output is replayable by the same Python verifier. The run rejected 360 classes and retained one. Each rejection includes its representative, the orbit size, one output, and three distinct even input representatives. These provide six separate inputs in the same fiber. The inverse-function calculation above and its one 24-element Frobenius orbit prove the stated value. The independent replay is recorded in residual-review.json.

## Sources

- [A401119 and the author's conjectured formulas](https://oeis.org/A401119).
- [Published OEIS table](https://oeis.org/A401119/b401119.txt).
- [Canonical statement at the inspected revision](https://github.com/lefttosolve2/open-math-agents/blob/487a2f368741f4cfd25986b6241ce5b51a0f4bf6/statements/oeis-a401119.lean).
- Lukas Kölsch, “On the inverses of Kasami and Bracken–Leander exponents,” Table 2. [DOI](https://doi.org/10.1007/s10623-020-00804-0).
