# Every adjacent pair with a seventh-power multiplier

For every nonnegative integer $L$, there are infinitely many positive integers $n$ coprime to 6 such that $1+n^7 2^k3^\ell$ is composite on both whole layers $\ell=L,L+1$, on the five diagonals $k-\ell\in\{-2,-1,0,1,2\}$, on the strip $k-\ell\equiv3\bmod4$, and on the grid $7\mid k,\ell$. All conclusions use the same $n$.

The compact 127-class certificate supplies a root $y$, a prime-to-6 modulus $H$ and a period $P$ coprime to 7 at $\ell=49$. The new classes in **seventh-pair-classes.json** cover all 716,040 residues on the next layer. Eight classes use carried moduli at $\ell=50$ and 169 use fresh, pairwise coprime moduli. Each fresh class $(a,e,d)$ has both a 7-free exponent period $e$ for 2 and an explicit 7-free period $u$ for 3. The verifier derives $u$ by removing all powers of 7 from $d-1$ and checking $3^u=1\bmod d$. This identity suffices for composite divisors too.

Enlarge $P$ by the corresponding periods of 3 at all eight carried moduli and call the result $S$. Choose a nonnegative multiple $t$ of 7 satisfying $t=49-L\bmod S$. On the old modulus set $n=6^{t/7}y\bmod H$. The old first-layer and carried second-layer conditions then hold on $k=a-t\bmod e$. On a fresh block, write $b=a-t\bmod e$, let $v$ be the inverse of 7 modulo $\operatorname{lcm}(e,u)$, and set
$$n=-(2^b3^{L+1})^{-v}\bmod d.$$
Then $n^7 2^b3^{L+1}=-1\bmod d$. CRT combines these prescriptions with $n=1\bmod6$. Translation by $(t,t)$ on the old blocks preserves the five exponent differences and strip. The odd-power factorization supplies a divisor on the seventh-power grid. Every root in the resulting progression larger than the fixed moduli gives proper divisors.

## Replay

```sh
node compact.mjs | diff -u compact-receipt.json -
node seventh-pair.mjs | diff -u seventh-pair-receipt.json -
node seventh-pair.mjs 642
```

The default example uses the pair 1,2 and has a 5,591-digit root and modulus. The script checks all 127 first-layer representatives, the 177 second-layer representatives and every residue of the complete second-layer period. The previously published first-layer checker certifies coverage of its 127 progressions. This result leaves other positive layers outside the stated diagonals, strip and grid open.
