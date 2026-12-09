# First nested divisors through $10^{17}$

Every integer $p=278460k+1$ with $1<p\le10^{17}$ that passes all 25 bit masks in the registered Sierpiński reduction has a positive pair $(s,d)$ for which $d\mid sp+1$ and $5s\mid d+1$. The attached certificate lists all 136,896 such denominators. Of these, 135,506 exceed the registered finite child's lower endpoint of $10^{15}$.

Write $q=(sp+1)/d$, $v=(d+1)/(5s)$, and $x=qv$. Then $s(5x-p)=q+1$. Because $q\mid x$, the exact registered weighted divisibility holds with $a=q$ and $b=1$. Moreover $q\le x$ and $5x-p\le q+1$, which give $p<5x\le3p$. Each row gives three strictly increasing integer denominators $x$, $spv$, and $qspv$. The smallest $q$ in this table is 353.

Two CRT traversals with different moduli produce identical sorted indices across all 359,118,006,177 progression positions. The Node verifier checks the masks and original divisibilities and constructs each weighted witness. The Python verifier independently uses integer multiplication to check $5xyz=p(xy+xz+yz)$ and $x<y<z$ on all rows. The generated CSV contains 2,697,337 bytes and has SHA-256 `7d784df4aaa06db11518f8825ead42702686371cdfe1acfc773a39c5409d4fda`.

Run `node direct-first.mjs REGISTERED_R2.lean first-through-1e17` and then `python3 verify-direct.py REGISTERED_R2.lean first-through-1e17`. The original parent has Git blob `2150a04f5e8de94335121fa6b1e97b2f2e2515d3`. The JSON files contain the two CRT periods, bounds, digests, eight explicit tail witnesses and independent replay. The finite coverage here is an integer certificate. The registered Lean finite child has a separate original checker.
