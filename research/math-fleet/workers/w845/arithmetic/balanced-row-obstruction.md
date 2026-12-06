# Balanced multiplicity rows fail in degree 33

Call a sequence of signs balanced when any two contiguous blocks of the same length contain numbers of minus signs differing by at most one. Give each of the nine partition rows constant \(+1\), and require only its positive multiplicities to be balanced. The rows may have different asymptotic densities, slopes or phases.

**Proposition.** In the unshifted nine-row product, thirteen distinct row-prefix tuples are flat through degree 32. None extends to flatness through degree 33. Of the fourteen degree-33 tuples extending these prefixes within the family, four have coefficient \(-4\), eight have \(+4\), and two have \(+6\). The obstruction is in degree 42 of the shifted product.

This includes, for example, the signs formed from mechanical words
\[
 a_k(m)=(-1)^{\lfloor m\alpha_k+\rho_k\rfloor-\lfloor (m-1)\alpha_k+\rho_k\rfloor}
 \qquad (m\ge1)
\]
for arbitrary independent real \(\alpha_k\in[0,1]\) and \(\rho_k\in[0,1)\). The block count of negative signs telescopes into a difference of two floors; at fixed block length it can take only two adjacent integer values. Irrational slopes therefore fall under the proposition as well.

**Finite verification.** At horizon 33 the nine rows require respectively \(33,16,11,8,6,5,4,4,3\) positive entries. First enumerate the balanced words of each required length by appending \(+1\) or \(-1\). On appending a letter, every new block is a suffix. Compare each suffix sign sum with all other blocks of its own length. Reject a difference greater than two. Internal windows were already checked, so this induction lists every finite word satisfying the balance hypothesis.

Build the prefix trie for each row separately. At each total degree \(d\), the new row entries are precisely those with \(k\mid d\) and \(m=d/k\). Their contributions to the product coefficient enter additively and with coefficient one. Compute the remaining part by ordinary convolution of the preceding row prefixes and branch on every combination allowed by the tries. Keep a tuple exactly when its new coefficient is \(-1,0\), or \(1\). Every infinite tuple has one enumerated prefix at each degree. Conversely the receipt supplies a finite mechanical realization of a surviving degree-32 tuple.

A second enumeration obtains its languages from the two-dimensional parameter space of mechanical words. At a rational slope \(a/b\), the word changes with intercept only at the residues \(-ja\bmod b\), \(0\le j\le n\), tested as intercepts divided by \(b\). Their cyclic order changes with slope only at rationals of denominator at most \(n\). Sample each reduced rational of that order in \([0,1]\), and the mediant of each neighboring pair for the open interval. All comparisons and floors are exact integers. The resulting language is compared word by word to the first enumeration at every required length. This verifies the finite agreement directly. For length 33 both constructions give 3,994 words. Independently sum the integer partition contributions while refining the possible words in each row. This reproduces all the per-degree counts and the final histogram.

| Unshifted degree | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Surviving row-prefix tuples | 4,763 | 5,954 | 4,317 | 1,235 | 1,666 | 417 | 13 | 0 |

The code reproduces both enumerations, the histogram and the explicit witness. The unrestricted problem allows sign words of arbitrary block discrepancy.
