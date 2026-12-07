# A transverse line and two adjacent layers whenever $K-L=3\bmod4$

For any nonnegative $K,L$ with $K-L\equiv3\bmod4$, infinitely many roots $n$ coprime to 6 make $1+n^7 2^k3^\ell$ composite on both whole layers $\ell=L,L+1$ and the entire transverse line $k=K$. The same root protects the five diagonals $k-\ell=-2,-1,0,1,2$, the whole strip $k-\ell\equiv3\bmod4$ and the grid $7\mid k,\ell$.

Retain the previous adjacent root modulo the product of its compact and adjusted adjacent divisors. Its root on the common old modulus is $6^{t/7}y$ for the compact seed $y$ and a multiple $t$ of 7 with $t=49-L\bmod P$, where $4\mid P$. The new horizontal table covers all 20,671,200 residues at normalized first exponent 0. The four carried moduli are 5, 13, 17 and 19, and the other 134 are coprime to the complete adjacent modulus.

Write $x=K+t$. Our hypothesis gives $4\mid x$. The single identity
$$18^4-1=104975=5(5\cdot13\cdot17\cdot19)$$
implies $2^x3^{2x}=1$ simultaneously modulo all four carried divisors. Thus if the base class is $a\bmod e$, its translated second exponent is $b=a+2x-t\bmod e$. At a fresh divisor $d$ the 3-period $e$ and a directly checked 2-period are coprime to 7. Invert 7 modulo their least common multiple and prescribe a seventh root of $-(2^K3^b)^{-1}\bmod d$. CRT combines these roots with the adjacent progression. The finite verifier checks every period, every representative divisibility, the full residue union and preservation of the entire adjacent progression; it requires no primality assumption for a chosen block.

```sh
node quarter-cross.mjs | diff -u quarter-cross-receipt.json -
node quarter-cross.mjs 4 1
node quarter-cross.mjs 8 1
node quarter-cross.mjs 467 456
```

The default uses the previously missing mod-12 case K=11,L=0 and produces an explicit 6,864-digit root and modulus. For its adjacent input the verifier invokes the previous transverse program at auxiliary K=L+3, then retains only its adjusted adjacent modulus before installing the new transverse table. The theorem covers the specified lines and additional named regions of the exponent plane.
