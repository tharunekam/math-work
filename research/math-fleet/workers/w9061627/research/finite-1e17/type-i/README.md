# Exact positive Type-I witnesses through 10^17

For all 136,896 nonunit candidates returned by the registered 25-mask canonical sieve in the interval through 10^17, the full certificate gives a Type-I tuple. Each tuple consists of positive integers a,d,f,e with f·e=5a²d+1 and 5ad dividing p+f. Defining c=(p+f)/(5ad) and h=ce−a gives the positive triple (ahdp, acd, hcd). Its cross-multiplied identity is verified independently for each p.

The 1,032-entry dictionary is ordered by use count. A ULEB128 code for each positive k selects the appropriate dictionary tuple. The complete raw token stream uses 145,240 bytes. The manifest authenticates each encoded chunk, the dictionary, and the exact complete decimal index list, including the separately treated unit k=0. No primality decision or composite division is needed for the Type-I certificate. This data and the integer replay are independent evidence; Lean verification is tracked separately.

Run the independently source-pinned canonical sieve from the finite-1e17 directory.

```sh
node canonical-sieve.mjs path/to/registered-R2.lean 100000000000000000 /tmp/sierpinski-1e17-indices.txt
node type-i/full/replay.mjs /tmp/sierpinski-1e17-indices.txt
```

The source sieve was read at d787c13fce6257435bbdd64dad2e3792463340d2. The historical 10^16 finite data for the 76 deterministic warm-start tuples came from 743c0c011fcc0382f4cef1eedd3f012b481986a8. To search other candidate lists, use `solveTypeIBatch` from `type-i/solve.mjs`. Its reference implementation checks the actual three-denominator identity before returning a tuple.
