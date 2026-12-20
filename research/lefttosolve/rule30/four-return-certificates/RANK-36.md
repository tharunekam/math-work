# Rank 36 and sharp bounds in every finite window

**Circumference 8 is the only true singleton/ring first-wrap agreement through 27,896,315,911. Every interval of one trillion consecutive positive circumferences contains at most 97 agreements.** The first statement uses the rank-36 computation. The moving-window bound also uses nine later published odd record values.

Both physical programs have now completed $2^{36}=68,719,476,736$ updates. The first differing site of the forward right-edge sequence is 84, so its 42 tested odd columns correspond to width 43 including the fixed origin in the reverse chart. Their complete necessary set of half-size residues modulo $P=2^{36}$ is

```
0 4 13948157956 15032385540 17179869184 30643585028 32212254724 34359738368 34359738372 51539607552 51539607556 65487765508 66571993092
```

The same direct comparison through 138 and the small half-size 4 check described in RANK-35.md apply. The first candidate after half-size 4 is 13,948,157,956. This gives the claimed exclusion interval. The 13 classes give an upper density $13/2^{37}$ among all positive circumferences. Adding the nine later published odd records refines this to $13/2^{46}$. The programs and their two independent chart conventions are described in RANK-35.md. Here the full rank-36 comparison reproduces 20 cyclic ordered nonconstant triples and 39 four-distinct-corner rectangle representations. Some lifts form regular cycles inside this necessary phase set.

## Sharp packing under the available tests

Let $R$ be the rank-36 set above, let $P=2^{36}$, and let $D=\{3,4,6,10,13,17,19,20,21\}$. These are the published odd record exponents $\{39,40,42,46,49,53,55,56,57\}$ shifted down by 36. The numerical records have the attribution and references in AGREEMENT-PROGRESSIONS.md.

Let $F(N)$ count the integers $0\le j<N$ having zero in every binary position in $D$. Let $M(s)$ be the maximum number of members of $R$ in any cyclic interval of $s$ consecutive residues, with $M(0)=0$. Write $L=qP+s$ with $0\le s<P$. In **every** interval of $L$ consecutive positive half-sizes, the number of genuine agreements is at most
\[
|R|F(q)+M(s)\big(F(q+1)-F(q)\big).
\]
For $H$ consecutive positive circumferences take $L=\lceil H/2\rceil$. This bound is sharp for the problem of imposing precisely the indicated necessary phase and pair-difference constraints. Actual Rule 30 has further constraints.

To prove the counting lemma, consider an interval of $N$ consecutive integers, with pair differences forbidden to have valuation in $D$. Split the interval by parity. When $0\in D$, the set must use just one parity, so choose the larger of the two recursive optima. When $0\notin D$, the two parities can be optimized independently and the two counts add. Within one parity divide differences by two and decrease each positive forbidden exponent by one. The counts in the two parities are $\lceil N/2\rceil$ and $\lfloor N/2\rfloor$. Induction gives exactly $F(N)$. In the interval starting at zero the elements whose forbidden bits vanish attain the result. Translation gives the same optimum at every other starting point, with the mask applied to the local offset. In particular $F(q+1)-F(q)$ is either zero or one.

The established dyadic flip law prevents two genuine half-sizes from differing by an odd multiple of $2^r$ at every listed record $r$. For any one low residue $b\in R$, write a half-size as $b+Pj$. On its consecutive index interval, the pair constraints are exactly those of the counting lemma. Two different low residues have valuation below 36, so the listed later constraints do not couple their choices. Each residue supplies $q$ or $q+1$ indices. Exactly the residues in an $s$-arc receive the extra index. Summing, then maximizing the arc population, gives the displayed formula. Each step can attain equality for the abstract constraints by choosing the optimal subset of each individual index interval.

| Number of consecutive positive circumferences | Upper bound on agreements in every such interval |
|---:|---:|
| $10^{12}$ | 97 |
| $2^{45}$ | 416 |
| $2^{58}$ | 106,496 |
| $10^{21}$ | 184,770,560 |

The finite check exhausts 1,904 independent optimizations over all subsets through length 13, including the origin maximization and every nonempty phase choice modulo 4. The calculation uses integer arithmetic for arbitrary window lengths.

```sh
node check-rank-extension.js rank36-forward.json rank36-reverse.json 36
node window-envelope.js
node window-envelope.js geometry-r36.json 500000000000
```

The final command takes a half-size window length and returns 97. The exact forward checkpoint is [faf87fd9](https://github.com/tharunekam/math-work/commit/faf87fd94f28a815d6958d644122ab8040cd1ba2), blob `7368901bd9a28d0c221d91a68f25cce139c360e9`. The reverse checkpoint is [b4bd667f](https://github.com/tharunekam/math-work/commit/b4bd667ff54d6032345acfad4964cb9c3f7d8dfa), blob `4d39a61f62fae5851d1d37d1e40ca644f129d5e1`. The true singleton center-frequency estimate and the signed ring-diagonal estimate remain open.
