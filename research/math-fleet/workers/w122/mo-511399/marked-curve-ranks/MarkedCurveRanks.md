# Mordell–Weil ranks of the 381 marked source curves

For the 381 primitive high-hit source curves $Y^2=(X+ab)(X+ac)(X+bc)$, all 381 rational ranks are now certified. They have ranks two (38 curves), three (189), four (131), five (22) and six (one). All seven source curves with five positive integral inputs have exact ranks.

| Coefficients | Rational rank |
| --- | ---: |
| $(1,2,53)$ | 3 |
| $(1,5,26)$ | 2 |
| $(1,24,97)$ | 3 |
| $(1,55,276)$ | 3 |
| $(1,84,10333)$ | 5 |
| $(1,571,27409)$ | 3 |
| $(5,24,3749)$ | 4 |

## Points outside the marked subgroup

Search the normalized rational input $u/v$ in lowest terms with $|u|\le131072$ and $v\le256$, excluding zero and the previously treated positive integral inputs. The test is the integer square condition $v(v+au)(v+bu)(v+cu)=z^2$. Each such point has monic coordinates $(abc\,u/v,abc\,z/v^2)$. Every prime with odd valuation in $v$ must divide $abc$, since otherwise the other three factors are units there. The program sieves using this condition and fourteen small primes, then tests exact integer squares. It found 5,519 distinct rational inputs over the 381 curves. An independent exhaustive rectangle $|u|\le128$, $v\le16$ checks all 704 points there.

On 111 curves the points include one new independent direction and on 13 curves they include two. Each new collection increases the binary rank of the good-reduction characters by its full size compared with the [previously 2-saturated subgroup](../two-saturation/TwoSaturation.md). Any nonzero integral relation modulo this subgroup can be divided by the common power of two in its free coefficients, using saturation. The resulting relation with an odd coefficient contradicts the independent character rows. The 137 directions therefore have unbounded order and are independent modulo that subgroup. The verifier enumerates every point of each finite curve used and checks its four quotient cosets, as in the [external rank certificates](../external-saturation/ExternalSaturation.md).

## Upper bounds by full two-descent

Write $e=(-ab,-ac,-bc)$ in this order. Under the standard Kummer embedding of $E(\mathbb Q)/2E(\mathbb Q)$, the first two coordinates of the square-class triple are represented by $X-e_0,X-e_1$ and the third is their product modulo squares. At a branch root its own factor is replaced by the product of the other two differences. The infinity point maps to the unit triple. The group law follows from the chord identity and the kernel from the rational halving criterion. On the real curve, the first two signs agree. A prime occurring to odd order in $X-e_i$ must divide $(e_i-e_j)(e_i-e_k)$; an odd pole order cannot occur on the monic cubic. These bounds give a finite binary space of candidate rational square classes.

The script computes the full local Kummer image at 2 and at every prime dividing any root difference. For an odd prime, a negative-valuation abscissa contributes only the unit class. On an integral residue disk with no branch root, all valuation parities and unit Legendre symbols are fixed. Disks containing roots are split recursively. Once a disk contains just one root and all other square classes are fixed, the square-product condition fixes the remaining class. For several roots at the same level, factors with the same residue at the next digit have identical leading-unit characters outside the branches. This allows enumeration to stop when every possible unit pattern has already appeared. At 2 the same procedure resolves the unit modulo eight, trying two additional binary digits on a root-free disk. Negative valuation $-2$ is treated separately; negative even valuations below $-2$ give the unit class. The identities and local solubility criterion are the classical full two-descent on a split Weierstrass cubic. [Zhang, §2.1](https://faculty.hfut.edu.cn/_resources/group1/M00/00/1A/rB_zSGjNVJmAIl9aAALyXZpvopo863.pdf)

Two independent binary calculations intersect the allowed images. The first imposes their annihilating characters as equations. The second starts with the permitted prime supports and takes successive kernels modulo the individual local images. The candidate dimension minus two bounds the rational rank. The second program also verifies all the original rational classes individually, including the primes, signs and rational squares remaining after division by their encoded class.

For 364 curves this already gives equality with the rational-height search. On the remaining 17, the scripts enumerate the 1,008 locally allowed class triples outside the known group. The intersection of the two quadrics $X-e_i=d_i(s/q)^2$ supplies rational points beyond the original height box. The first search gives 228 witnesses on 13 curves. Parametrizing one conic through a rational point produces a binary quartic for the remaining condition. Thirty exact quartic lifts supply the missing direction on $(1,5544,1330561)$. The final rank-four curve $(1,22861,38406481)$ has an additional rational point of square class $(1,1905,1905)$. This is the previously unrepresented coset in the computed two-Selmer group. The [exact coordinate certificate](LastRank.md) supplies the rational point, its three branch square roots and a standalone integer verifier. The compact certificates list the additional independent points and their good-reduction witnesses.

## Two nontrivial Cassels pairings

The two-dimensional gaps on the following curves are closed by an alternating Cassels pairing. In each row the two indicated classes lie in independent cosets of the represented rational image. Their pairing is $-1$ at 2 and $+1$ at every other place.

| Curve | First square-class triple | Second square-class triple |
| --- | --- | --- |
| $(1,571,27409)$ | $(-14,-266,19)$ | $(6,6,1)$ |
| $(1,1824,269953)$ | $(2,1,2)$ | $(3,1,3)$ |

For each cyclic index the conic is $(e_j-e_k)T^2+d_jV_j^2-d_kV_k^2=0$. The certificate supplies a rational point, its primitive tangent form $L_i$ and one finite-precision local point at every exceptional prime. The three Hilbert symbols $(L_i(P_v),d_i')_v$ give the local pairing. The second class is positive, so the real contribution is trivial. At an odd prime outside the recorded set, both the covering curve and its primitive conic tangents have good reduction, giving trivial local contribution by Cassels's good-prime lemma. The verifier independently checks the sixteen finite-place records, nonzero tangents and exact Hensel inequalities that lift all coordinates without changing the Hilbert symbols. It evaluates the 2-adic symbols on the square-class basis $-1,2,5$.

A represented rational class pairs trivially by the Hilbert product formula. Bilinearity and alternation show that a nonzero pairing on a quotient of dimension two precludes any further rational class there. This gives both rank upper bounds without assuming finiteness of the Tate–Shafarevich group. [Cassels formula and good-prime lemma, Zhang, §2.1](https://faculty.hfut.edu.cn/_resources/group1/M00/00/1A/rB_zSGjNVJmAIl9aAALyXZpvopo863.pdf)

## Search for six positive integral inputs

On the 124 curves enlarged by the initial rational-height search, all signed words of length at most nine, with rational torsion translates, give 2,395,568 finite abscissae. Exactly 2,007,300 are outside the starting subgroup. Across both orientations, 10,730,315,769 pair candidates containing a new point reduce to 29,065,316 indexed gcd tests. Only $(27,79,559)$ admits a common valid integral normalization, giving $(x,y)=(1,1120),(337,6755840)$. The singleton search at signed radius five and quotient at most 20,000 generates fourteen normalized coefficient triples. Exact Pell projection through $10^{1000}$ confirms that thirteen have one input each and one has the two listed inputs. These computations leave the six-input statement open.

Reproduction uses Python, SymPy, C++20 and GMP. Source-point division certificates are in the sibling `two-saturation` and `three-saturation` packets. The independent finite quotient verifier and singleton normalization are in `external-saturation`; the elliptic C++ header is in `rational-halving`. Unpack `rank-ledgers.zip`, place the prior `two-orig-certificates.jsonl.gz` and `extension-witnesses.json` in that working directory, add these siblings to `PYTHONPATH` and run `verify_independent.py height131k-by256.jsonl independent-heights.jsonl`, `selmer_cover.py`, `verify_pairing.py`, `quartic_points.py`, and `cover_points.py`. The latter prints the exact rank histogram. The point-construction sources reproduce the stored ledgers. The local-disk search can be repeated with `python rank_bounds.py height-source-input.txt all-rank-full.jsonl 1000000000`.
