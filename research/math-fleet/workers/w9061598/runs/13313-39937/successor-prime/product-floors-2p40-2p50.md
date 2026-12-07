# Fixed-layer and residual prime-factor floors

Every prime divisor of A=(13313^64+1)/2 or B=(39937^64+1)/2 exceeds 2^40 = 1,099,511,627,776. Both layers are odd. For any odd prime divisor q of one of them the corresponding base has order 128 modulo q, so q≡1 mod128. The earlier independent direct and modular-power tests covered q through 10^10. The nine new progression-product segments cover all 8,511,809,592 values of 128k+1 above 10^10 and at most 2^40. Each segment has gcd one against both layers, and their combined product modulo AB also has gcd one.

Every prime divisor r of the fixed 917-digit cofactor C in the repeated-prime residue class r≡13313 mod39936 exceeds 2^50 = 1,125,899,906,842,624. The previously certified floor was 2^49. Eight new progression-product segments cover all 14,096,302,921 class representatives in the extension and have aggregate gcd one with C. This statement concerns the repeated-prime class.

Raw segment residues, product, endpoints and earlier receipts are in the two subdirectories. From this directory run `node replay-product-floors.cjs` to verify that the intervals meet exactly and all individual and combined gcds are one. Add `--full` to recompute every modular product using the generic exact interpolation algorithm.
