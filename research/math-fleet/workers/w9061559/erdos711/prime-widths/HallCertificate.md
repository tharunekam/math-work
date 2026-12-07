# An exhaustive Hall certificate for 111 slots and primes through 59

The file hall-111-dag.json records an explicit finite certificate for the universal upper bound. Coordinates 0,…,110 specify the slots relative to the first integer. There are 17 rows. For each prime p the p allowable columns, in increasing r=0,…,p−1 order, consist of the slots y for which r+y is divisible by p. Every actual interval with first integer z has the column r=z mod p in each row.

## What a cell means

Fix a Hall cardinality k. A cell carries a nonnegative integer need and a set U of slots. Starting from (k,∅), a skipped row leaves both coordinates unchanged. Including a row replaces need by need−1 and replaces U by its union with any one allowed phase column. Thus every k-row subfamily and every choice of its phases has a path.

If |U|≥k, all descendants already have the required slots. If fewer than need unprocessed rows remain, the path cannot produce a k-row selection. Both conditions discharge a successor immediately. Every other successor must occur in the next supplied layer. A cell with need=0 and |U|<k fails. At the last layer only enough occupied slots or positive remaining need are accepted.

To prove soundness, suppose k actual rows in some interval had fewer than k neighbors. Follow their exact include/skip choices and phases. Every prefix would have fewer than k neighbors, since its union lies inside the deficient final union. Enough rows to complete the choice would always remain. Therefore the certificate forces each successor into the next layer. At the end it forces a cell with need=0 and |U|<k, which the terminal test rejects. This contradiction proves Hall’s inequality simultaneously for each interval and cardinality. Hall’s finite marriage theorem supplies the matching.

## Certificate and validation

The certificate has 18 arrays, one for each k from 0 through 17. Each has 17 frontiers, one after each successive prime. A hexadecimal cell with integer value v encodes need=v mod 32 and membership mask U=floor(v/32). Bit y is set exactly when y is occupied. The initial singleton is implicit. The positive certificate is 166,032 bytes. Its verifier checks 5,974 cells and 234,445 successors. The largest frontier has 947 cells. Four altered certificates, each missing a mandatory cell, were independently rejected.

The first verification is a positive computational replay of the complete certificate. The generic Lean checker and concrete interval semantics are tracked separately. A generated theorem using decide +kernel is an individual kernel check only when its Lean invocation returns success with an acceptable axiom audit. A #eval Boolean supports an executable replay and does not constitute that theorem.

Run from the certificate directory:

```sh
python3 hall_dag.py verify hall-111-dag.json
```

The model above is stronger than the check of just one offset. CRT is needed to turn arbitrary phase assignments into lower witnesses. The upper argument already covers actual positive starts because each one induces allowed residue columns.
