# Exact transfer from primes already available

For integers \(x,m\ge0\), define \(D_x(m+1)\) as the minimum diameter of \(m+1\) different natural numbers omitting a residue modulo every prime at most \(x\). Primes larger than \(x\) impose no condition. A progression of multiples of the primorial through \(x\) supplies a witness at every cardinality. When \(m+1\le x\), this agrees with the ordinary minimum diameter \(H(m+1)\), since each larger prime exceeds the cardinality. The cutoff-restricted definition is an elementary inverse form of the usual interval sieve-packing problem.

A half-open interval of length \(L\) contains at most \(m\) such sites for every choice of residues if and only if \(L\le D_x(m+1)\). If \(m+1\) sites fit they have endpoint difference at most \(L-1\); conversely an attaining tuple fits as soon as \(L>D_x(m+1)\). Apply this after an interval covered through \(x\), preserving its old congruence classes and assigning one fresh prime per survivor. If \(x\le z\) and \((x,z]\) contains at least \(m\) primes, the **actual maximal covering function** satisfies
\[
                      Y(z)-Y(x)\ \ge\ D_x(m+1).
\]
There is no restriction connecting \(m\) and \(x\). This is an exact local threshold for a single translated interval subject only to the old missing classes. The full maximum \(Y(z)\) can gain further from the special phase of the maximizing old interval, or from assigning one fresh prime to several sites.

Brunel’s [Extension687](https://github.com/francoisbrunel/open-math-agents/blob/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2/research/erdos687/Extension687.lean) already proves the ordinary-diameter transfer when \(m+1\le x\). His archived manuscript also compares long consecutive unit gaps with a single gap after assigning fresh primes to internal survivors. The minimum admissible tuple diameters are classical. For published data and attributions see [the narrow admissible tuples database](https://math.mit.edu/~primegaps/) and Clark and Jarvis, *Dense admissible sequences*, Math. Comp. 70 (2001).

## Finite data

The attached table gives \(D_l(k+l-1)\) for all 990 size pairs \(2\le k\le l\le45\). Each row records \([k,l,H(k)+H(l),D_l(k+l-1),n_-,n_+,A]\). Here \(A\) is an explicit normalized tuple at the claimed optimum, \(n_-\) is the number of nodes in the independent integer-list exclusion at the preceding even width, and \(n_+\) counts the nodes used to recover the witness. Every set containing zero chooses a nonzero missing residue at each prime. If a current survivor set already omits a class, all subsets remain feasible at that prime; keeping the complete set accounts for every such choice. Translation by the minimum normalizes a candidate, and parity rules out intermediate odd diameters.

A bit-mask search and a second implementation using ordinary lists agreed on all 990 minima. The second search examined 4,409,447 nodes and retained 45,540 explicit witness entries. The Python replay checks all tuple sizes, endpoints and missing residues, then verifies every no-solution search at width two less. No probabilistic or numerical tolerances enter. The largest saving over the two ordinary diameters in this table is 64, attained for example at the pair \((37,41)\), with baseline 356 and exact clipped threshold 420.

For 59 sites one gets \(D_{19}(59)=296\) and \(D_{23}(59)=300\). A 59-point witness of width 300 in the cutoff table omits a residue at every prime up through 59, so \(D_x(59)=300\) for every \(x\ge23\). Thus 58 fresh primes give \(Y(z)\ge Y(x)+300\) once \(x\ge23\). The dedicated Lean finite gate directly exhausts all old congruence choices on 300 consecutive sites, with no normalization assumption on the origin. Its soundness statement and the generic interval-sieve threshold feed directly into the canonical \(Y\) conclusion. Only a completed, independently audited workflow is a Lean acceptance receipt.

For multiple blocks, one may partition them into pairs and sum the applicable thresholds. The estimate concerns local finite increments. The asymptotic order of \(Y(x)\) required by Erdős 687(i) remains open.
