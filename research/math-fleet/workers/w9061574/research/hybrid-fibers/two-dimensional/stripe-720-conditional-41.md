# Closing all four low children of a 41-coordinate affine cover

For a single 508-digit multiplier congruence, every pair k=9+3,603,600u, l=1+3,603,600v yields a proper divisor of 1+m·2^k·3^l. The 93 supplier primes are compatible with the previous 166,289 stage-16 multipliers and an (E/41)-power seed as in the earlier certificates. They include 91 existing slots with newly chosen phases and two further primes. This doubles each coordinate range of the earlier 7,207,200-period cell, giving four times its area in a fundamental period. The earlier packet's 91 multiplier residues and these newly optimized 91 residues are different variants.

Every prime has joint order 41h with h dividing 7,207,200. For 81 of the first 91 primes, h already divides 3,603,600. For the remaining ten, the low condition depends on the parities of u and v and may be prescribed on either half. On the high plane the exponent pair obeys an affine equation k+d·l=c mod 41, or l=c in the vertical-normal case. High and low conditions are independent by CRT.

The 91 chosen high/low phases alone miss exactly three states:
(0,1,9,28), (1,0,9,28), and (1,0,18,11), in the order u mod 2, v mod 2, k mod 41, l mod 41. Prime 5,276,701 of order 41·42,900 supplies k+38l=7 mod 41, covering the first two. Prime 6,715,801 of order 41·81,900 supplies k+6l=2 mod 41, covering the third. Both have no parity restriction. Their multiplier and root residues are respectively (4,793,046,3,409,285) and (4,843,089,540,348). The checker verifies all 6,724 combinations, separately checks the 82×82 ordinary discrete-log selector used by Lean, and reconstructs the coprime CRT data. It checks disjointness from all 166,289 prior rows.

## Necessity of the low class

In the new high-line arrangement 78 lines have a private high point, one lying on no other high line. Every one of these 78 is parity-unconditional. Consequently a fully covered low cell must activate all 78 corresponding low congruences. With coordinates shifted by (9,1), their Hermite normal form is diag(3,603,600,3,603,600), of index 12,985,932,960,000. It follows that the (9,1) cell modulo 3,603,600 is the exact set of fully covered low phases for this particular 93-prime system. In the coarser construction all 91 high lines were indispensable, forcing a smaller 7,207,200-period class. The new redundant high lines permit parity-dependent changes of supplier.

```bash
python3 stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_conditional_41.mjs /tmp/w74-7735.json
```

`ConditionalPencil41Data.lean` and `ConditionalPencil41.lean` encode the positive infinite cell and arbitrary positive linear multiplier lifts. The root and exact-low-classification checks are arithmetic parts of the separate Node verifier. This private construction is a partial result for the open two-dimensional root.
