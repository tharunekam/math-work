# Independent review of the strict joint prime bound

For the precise endpoint problem with $U=a^2/(2d^2)$, $a>0$, $d>1$ and $\gcd(d,10a)=1$, assume $\Gamma(U)>0$ and $8\Gamma(U)$ is a rational square. Write $d^2,e^2$ for the prime-to-ten parts of the reduced input and output denominators. I verified the [final supplier theorem](../affine-positive/final-suppliers.md). The largest prime of $de$ must be **strictly greater than $56{,}598{,}313$**. The proof combines a finite calculation at the specified prime with the previously established exclusions of all smaller joint maxima. It applies to every numerator and both unknown denominators satisfying these hypotheses. It leaves open the original infinitude question in A087597.

## The two common shifts

Assume the joint maximum is $Q=56{,}598{,}313$. The [shared-supplier review](affine-shared-small-grid-review.md) gives joint support contained in $\{3,31,487,Q\}$. The powers of $31,487,Q$ in $d,e$ are at most one, and the powers of three are at most three. The latter follows from $2\max(v_3(d),v_3(e))\le2+5$ and integer exponents. Let $L$ be the least common multiple of the eventual input and output periods. Either eventual period equals the order of ten modulo the respective cyclic denominator, including period one for denominator one.

- If $31\mid de$, then $\operatorname{ord}_{31^2}(10)=465=3\cdot5\cdot31$. The orders for $3^{2a}$, $487^2$ and $Q^2$ have no factor five. Hence $v_5(L)=1$, $H=L/5$ is a multiple of every other component order, and $10^H$ has order exactly five modulo $31^2$.
- If $487\mid de$, then $\operatorname{ord}_{487^2}(10)=486=2\cdot3^5$. The other components have three-adic order valuations at most four. Hence $v_3(L)=5$, $H=L/9$ has $v_3(H)=3$, and $10^H$ has order exactly nine modulo $487^2$. It fixes $31^2$, $Q^2$ and the components $3^2,3^4$. For $3^6$, the formula $v_3(10^H-1)=2+v_3(H)=5$ gives $10^H\equiv1+c3^5\bmod3^6$ with $3\nmid c$. Its $j$th power is $1+jc3^5\bmod3^6$, so that side acquires a possible linear translation $\ell j/3$. This term is needed even on a side without 487. The code permits it on both sides in all three placements.

These checks use orders of the *squared* cyclic denominators. They also account for the possible $3^6$ on the same side as 487.

## Exact domains and coverage

Take $(h,q,t)=(5,31,1)$ or $(9,487,3)$ with $g=10^{\operatorname{ord}_{q^2}(10)/h}\bmod q^2$. At the common shift the tail on each side has the form
\[
 y+\frac{\alpha g^j}{q^2}+\frac{\ell j}{t}\pmod 1 .
\]
The Chinese remainder theorem gives $\alpha=0$ for absence of $q$, and a unit modulo $q^2$ otherwise. Each side may choose every $\ell\bmod t$, independently. The actual multiplier is $g^u$ for one common unit $u\bmod h$. The same relabeling of the two sets of positions replaces $g^u$ by $g$. Since $t\mid h$, $u^{-1}\bmod t$ also reparametrizes each slope. Equality at corresponding cyclic positions therefore implies equality at the first $\min(h,8)$ new labels. At the next ordinary decimal position both parameters multiply by ten in their respective moduli. Allowing new independent real common phases at each position enlarges the set being tested.

The implementation uses the previously reviewed [right-continuous prefix formula and ordered signature](affine-shared-small-grid-review.md). Each padded three-digit input block is converted to its two absolute differences after adding the common input integer translate. Output words modulo 100 allow elimination of the common output translate. For an eventually all-nines output representing a terminating rational, the actual constant output word is included in the absent-supplier zero-slope case. Allowing all real phases also includes both stationary two-digit words 00 and 99.

Only the input is normalized by ordinary rotation. For 31 there are $930$ unit profiles, each of orbit length $465$, and one zero profile. There are two active input representatives and one inactive one. For 487 there are $487\cdot486$ unit residues of orbit length $486$. The three slopes are all fixed by multiplication by ten modulo three. This gives $3\cdot487=1{,}461$ active input representatives, three inactive ones, $710{,}046$ active output profiles, and three inactive ones. The product counts below include precisely the cases where the supplier occurs somewhere. The batching code uses at most 63 of the 64 unsigned mask bits and records a retained pair's input identity while advancing its output. Zero-supplier parameters on both sides are the only placement deliberately skipped for a given $q$.

| $q$ | Initial pairs, output only / input only / shared | Shared pairs remaining after each ordinary position |
|---:|---:|---|
| 31 | 930 / 2 / 1,860 | 3, 2, 2, 1, 1, 1, 0 |
| 487 | 2,130,138 / 4,383 / 1,037,377,206 | 67, 4, 1, 0 |

All split placements disappeared at the first position. I independently compiled the frozen source and ran both arguments. Both exited zero with empty runtime stderr and the emitted JSON agreed with the frozen receipts after removing the final line ending.

I separately implemented a complete second comparison for both suppliers. This version used the inverse generator, the lexicographically last input representative, chunks of 52 input identifiers, and direct floored prefix values after translating the last retained coordinate to zero. It sorted and deduplicated the exact fractional cut values. The invariant was the seven-bit-packed list of adjacent-coordinate differences modulo 100. Starting counts agreed in all three placement categories. For 31 the second program obtained exactly the same seven successive shared counts. For 487 it obtained 59, 2, 1, 0 shared survivors, with both split categories empty after the first test. The first-round counts can differ because the inverse generator changes which eight labels of the nine are selected and the alternative representative changes the first ordinary position. Either exhausting sequence is sufficient. Both independent jobs exited zero with empty stderr. The independent C++ source used for this review had SHA-256 `dfc86d3fe9ff14f46e01337ad3bf14d1ae4d6311eb7548585c0596f6056d9a3d`.

## The strict bound

No placement of 31 or 487 survives at joint maximum $Q$. With support contained in $\{3,Q\}$, an output containing $Q$ forces the input to contain $Q$ by period divisibility: only $Q$ contributes an order divisible by eight. Thus $d=3^aQ$. With 487 absent, the three-primary order inequality gives $a\le1$. Both remaining inputs $Q$ and $3Q$ were already excluded at this joint maximum. The [earlier sieve and exclusions](affine-prime-order-descent-review.md), [single-$Q$ review](affine-exceptional-q-review.md), [three-times-$Q$ review](affine-three-q-review.md) and [three-primary graph review](affine-three-grid-cycle-review.md) supply the remaining implications. In particular the outcome depends on the full conditional $3Q$ orbit calculation, as well as the all-placement tests here.

This is a quantified lower bound on the maximum of the combined denominator support, even when $e$ is unknown. Larger exceptional primes still give possible maximum values. The argument supplies neither a positive affine identity nor an exclusion for an arbitrary fixed input denominator with unrestricted output primes. The proof and the two replays are ordinary mathematics, with no new Lean run or official checker verdict.

## Frozen sources

| File | SHA-256 |
|---|---|
| [Theorem](../affine-positive/final-suppliers.md) | `95749cf833e66a6fbc2fbc5a7854bcd0026a284a30b9954d01e76790045a37c9` |
| [C++ program](../affine-positive/final_suppliers.cpp) | `4f9937103772f9d3477fa1c8bdc580291f9749509792b2fd83fa5fabaa28b196` |
| [31 receipt](../affine-positive/final-supplier-31.json) | `5fb9a0e04ef68069c0d4fbae28ac3a4d5a43e22f0e1e40e9b170220895965f0c` |
| [487 receipt](../affine-positive/final-supplier-487.json) | `d0a46eadd23cf7774bccc24f19eb1bd9f90b9d4b2d2af172c8b73ed516b08a47` |
| [Shared-supplier review](affine-shared-small-grid-review.md) | `43db11c5aca91c839a832e53ea7c23f1e405c24f310251dc01aa48799b109e02` |
