# A direct conditional lower bound for every one of the 966 binary signatures

On each parity and each assignment at 3, 7 and 23, let `b` be the corresponding entry of `binary_prefix_lower` in `two-exception-localized-fibers.json`. Let β be the established unconditional full dyadic survivor density for that parity in the original exception work. The full binary survivor measure on this signature is at least β+(b−1112)/4096. This bound applies for all 966 parity/signature combinations. The statement concerns the full measured space at that signature, with the rest of the fields assigned arbitrarily.

## Certificate

The finite first 21 fields have true periods dividing 1536. On each parity take the 16 legal phases (h,g) in {0,…,5}², ordinary index 2h+12i and squared index 2g+12j, with 0≤i,j<128. This gives 262144 equally weighted points. The three fixed residues are selected from the signature s by s modulo 3, floor(s/3) modulo 7 and floor(s/21). Each other characteristic's residue is arbitrary.

At any node count the multiplicity of each available residue of each unfixed field on the remaining points. Subtracting the sum of the fieldwise maximum multiplicities from the number of remaining points gives a lower bound for every continuation. At nodes where this falls short, branch on each residue of the next field. Choices are sorted by decreasing multiplicity. The old marginal bounds for all other fields continue to hold after one choice, so the remaining choices can be discharged together when their removal plus the sum of those bounds is small enough. An absent residue deletes zero points and is dominated by every present choice. The verifier exits unsuccessfully if its search budget expires before it reaches the target. The 966 successful outputs record the smallest proved leaf bound and the number of visited nodes.

The earlier unconditional 21-field floors are J=67552 and 67600. All deductions from those floors to β in the earlier dyadic calculation are absolute full-space upper bounds on subsequent deletions. The entire remaining T=4096 primitive support previously received 18 copies of the upper charge 670220511199830/2^60. Its unreconciled primitive integer is a single prime by the ECPP certificate on W47 at 89e86698bf5ac05177dac38be801e0cceeb47fc9. The standalone 20-bit histogram verifier finds at most 224/4096² for that field in each parity. The conditional check conservatively uses 272/4096². The resulting independent improvement G is at least 12045277503924748/2^60. Accordingly the conditional finite target is

    J + 64(b − 1112) − floor(262144 G).

Subtracting the absolute tail upper bound J/262144−β−G from that finite target divided by 262144 proves the claimed inequality. This derivation uses the newly computed conditional finite floor throughout. It requires no localization of a difference of joint minima.

## Applications and scope

The global conditional mass at each signature is the exact premise for the conditional costs in the nine-field and 21-field residue censuses. Individual low-label upper bounds in those computations follow directly from their three fixed residues. Substituting the certified measure here therefore restores the original nine-field lower-density estimate and the 94.1081337% lower bound of THREE-EXCEPTION-RARE-RESIDUES.md. The local smoothness lemma can be applied to an inclusion-minimal cover with at most three exceptional fields: for a prime q≥7 occurring in an exceptional normalized period, remove just the exceptional fields seeing q. By minimality the proper subfamily has an escaping witness. Keep its phase and all coordinates outside q fixed. Regular fields outside q and the exceptions omitting q stay avoided, while the regular q-primary family retains its previously proved lower fraction in this phase. The absolute q-fiber charge for at most three distinct deleted exceptions is strictly below that fraction by THREE-EXCEPTION-PRIME-SUPPORT.md, THREE-EXCEPTION-ELEVEN.md and THREE-EXCEPTION-SEVEN.md. Higher powers are treated by the same order-q coset bound as in those proofs. Thus the smoothness restriction holds on the chosen minimal cover, independently of the number of exceptions in smaller covers.

The finite tests here do not range over arbitrary subsets of binary labels. The terminal binary-subset calculations in the universal two-exception theorem and its derived pointwise finite-window consequences require a separate certificate. The conservative 92.10513% calculation remains an independent lower bound.

## Replay

With the original pinned JSON inputs in the parent directory, run the following from a working directory containing the two source files. The program uses about 42 MiB of grids per parity, plus residue counts and live vectors. Node and the C++ program must use the same host byte order.

```sh
node build-conditional.mjs ../two-exception-localized-fibers.json ../normalized-dyadic-sharpen.json
g++ -O3 -std=c++20 conditional-prefix.cpp -o conditional-prefix
./conditional-prefix 0 > certified-even.tsv
./conditional-prefix 1 > certified-odd.tsv
```

The five output columns are input parity, signature, target, smallest certified leaf bound and number of search nodes. The T4096 histogram source and its ECPP reference are part of the same checkpoint.
