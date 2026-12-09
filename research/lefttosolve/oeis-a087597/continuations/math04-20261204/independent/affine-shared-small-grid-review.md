# Independent review of shared supplier primes

I verified the following conditional statement of the [shared-supplier theorem](../affine-positive/shared-small-grid.md). In the full-degree affine endpoint problem, suppose the nonterminating input and its positive rational-square derivative endpoint have cyclic denominators $d^2,e^2$, and the largest prime of $de$ is $Q=56{,}598{,}313$. Every prime dividing $de$ then lies in $\{3,31,487,Q\}$. The conclusion covers all numerators and phases under these hypotheses. No result here settles A087597 or certifies an affine identity.

## The common orbit index

The [split-supplier review](affine-mixed-small-grid-review.md) establishes the period and support premises. For each row below, both cyclic denominators in the shared case contain $q^2$, the exponent of $p$ in the joint period $L$ equals one, and $H=L/p$ fixes every component except $q^2$ and an optional $p^2$. On both sides $10^H\bmod q^2$ has order $p$ and equals the *same* $g^v$, where $g=10^{\operatorname{ord}_{q^2}(10)/p}$ and $v\ne0\bmod p$. Write the $q^2$ coordinate as a unit $a\bmod q^2$, and absorb the $p^2$ coordinate's stationary part and all other stationary components into a common phase on that side. Reindexing *both* orbits by $j\mapsto v^{-1}j$ gives the parametrization
$$
y_i+a_i g^j/q^2+\ell_i j/p,\qquad
y_o+a_o g^j/q^2+\ell_o j/p\pmod1 .
$$
The permutation preserves equality at matched positions, including when the program keeps the first $k=\min(p,8)$ new labels. The two coefficients $\ell$ can be enumerated independently over all residues modulo $p$. The next ordinary digit shift multiplies each $a,\ell$ by ten modulo its own modulus. The map is a permutation, so an actual cyclic endpoint reaches an enumerated input representative after sufficiently many ordinary shifts, with its output in the exhaustive output list.

## Prefixes, translations and comparisons

At each label let $r=(pa g^j+\ell j q^2)\bmod D$, $D=pq^2$. Write the free phase for a width-$w$ block as $10^wy=C+\eta$, $0\le\eta<1$. Its word equals $C+\lfloor 10^w r/D\rfloor+\mathbf1_{(10^wr\bmod D)+D\eta\ge D}$ modulo $10^w$. Thus zero and the left ends of the threshold cells cover the entire phase circle, including the floor convention at each boundary. Even width-three words beginning with zero enter the computation. The two successive absolute digit differences yield a width-two output word from 00 to 99. The code enumerates all 1,000 input values of $C$ before taking these differences. On output, varying $C$ adds a common integer modulo 100. Subtracting the first output word coordinatewise modulo 100 removes exactly that freedom, preserving the order of the retained labels. Encoding the remaining $k-1\le7$ normalized entries in base 100 fits in an unsigned 64-bit integer and is injective at fixed $k$. The hash table checks equality of the integer keys. The largest simultaneous input mask uses 21 of the available 32 bits.

Each ordinary shift is tested with fresh independent continuous phases on both sides. This relaxes the digit dynamics, so rejecting a pair under this relaxation excludes the actual pair. Normalizing the input alone leaves every output profile in its original labelled alignment. The subsequent round updates both parameters together and preserves the input identifier. In particular one possible output alignment cannot stand in for a different alignment at the next position.

## Replays

I compiled the [frozen C++ source](../affine-positive/shared_small_grids.cpp) with C++17 and optimization and ran all four arguments. All four executions exited zero with empty runtime stderr. The emitted JSON matched the respective stored receipt after removing the final line ending. The compile-time indentation warning concerns the output comma flag's unconditional update and has no effect on the enumerated sets.

| $p,q$ | Input representatives | Output profiles per input | Joint pairs | Author's survivors by successive positions | Independent survivors |
|---|---:|---:|---:|---|---|
| 7,127 | 21 | 112,014 | 2,352,294 | 5, 0 | 5, 0 |
| 11,23 | 11 | 5,566 | 61,226 | 1, 0 | 0 |
| 13,599 | 6 | 4,656,626 | 27,939,756 | 0 | 0 |
| 23,599 | 4 | 8,238,646 | 32,954,584 | 0 | 0 |

I also implemented the full labelled comparison separately, with the inverse order-$p$ generator and the lexicographically *last* input-orbit representatives. These changes can alter the first-round counts because the selected eight labels and the starting ordinary digit may differ. For each candidate I translated the last retained residue to zero, took direct integer floors at the sorted distinct fractional thresholds, encoded successive-coordinate differences in seven-bit fields, and propagated the surviving pairs by a joint shift. This second calculation covered the same profile counts, with zero final survivors in all four cases. The auxiliary C++ source used for this review had SHA-256 `7437848f7e4701868f628f6362bf78f901c479a750353e94aed2f1b3959b8a3d`.

## Consequence and remaining denominators

The split and shared results exclude $q=127,23,599$ from both $d$ and $e$. In the prior [exact order table](../affine-positive/exceptional-q.md), 7, 11 and 13 require respectively 127, 23 and 599 as suppliers. The [prime-order inequality](../affine-positive/prime-order-descent.md) therefore excludes these three dependent primes as well.

The surviving list is a finite denominator reduction at this *specified joint maximum*. The period of the output divides that of the input. Hence $Q\mid d$ (only $Q$ contributes an order divisible by 8), $31\mid e\Rightarrow31\mid d$ (only 31 contributes an order divisible by 5), and $487\mid e\Rightarrow487\mid d$. For the last implication, 487 contributes $3^5$ to its order, whereas all remaining components together contribute at most $3^4$, since $v_3$d$\le3$. Orders give exponents at most one for 31, 487 and $Q$ on either side. The [three-primary bound](affine-three-grid-cycle-review.md) gives three-exponents at most three when 487 occurs and at most one otherwise. A coarse upper bound for ordered denominator pairs is $3\cdot2\cdot(4+2\cdot16)=216$. The factors count three allowed placements of 31, two placements of $Q$, and the possibilities for 487 together with the two three-exponents. This bound counts extra pairs, including previously excluded inputs. It provides a precisely delimited affine search. An arithmetic witness would still have to satisfy the endpoint requirement and the remaining parts of the full construction. Larger exceptional joint primes and families outside the affine class remain outside this proof.

## Frozen inputs

| Source | SHA-256 |
|---|---|
| [Shared theorem](../affine-positive/shared-small-grid.md) | `b4bb767e47a2a89ecc78b4ee6fa277743a22127f521580628584f176751a143d` |
| [C++ enumerator](../affine-positive/shared_small_grids.cpp) | `35bcbc4ed37c6bad6fca157719749a54feb6da9dfa751b501dfad9f89caeb05a` |
| [7,127 receipt](../affine-positive/shared-grid-p7.json) | `7222e2c6a4c87266e75cc2d45c37588424539b32f9467bd829a0452e0e4a4f84` |
| [11,23 receipt](../affine-positive/shared-grid-p11.json) | `cfcc4c7f877691675aa14defc9c469957f8860b2357532dff3aaf7dd215051a2` |
| [13,599 receipt](../affine-positive/shared-grid-p13.json) | `b4e20b6cd41ceb9e6754f94abd99cee95f76b205a2470af9f28014ecd95822be` |
| [23,599 receipt](../affine-positive/shared-grid-p23.json) | `885e8f5acfc8e7138ad3ce1529b725d20889cfd4f86b678ca4ea713cb106adaf` |
| [Split-supplier review](affine-mixed-small-grid-review.md) | `f1a0483b355bc291391781e2901f8478ad67df14603c30c18a6071bb2c343ceb` |

Both enumerations and the argument are ordinary finite mathematics. I performed no Lean run or official checker submission.
