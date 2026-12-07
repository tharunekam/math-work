# All order-32 words of energy two

Any nonidentity permutation with sum of squared displacements equal to two changes exactly two labels by one unit. Bijection forces a transposition of neighboring labels, giving precisely 30 words. Run `node verify.cjs` to identify the four remaining such words in the predecessor trie and independently price all of them with the original exact kernels. The label permutation is its own inverse for a transposition, so the first-label ordering used by the prefix trie is the same word.
