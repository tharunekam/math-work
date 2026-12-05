# All rational origins on the harmonic root configuration, including every quadratic twist

The real congruent-number curve $Y^2=X(X-n)(X+n)$ has equally spaced finite roots. An origin above its largest root, followed by a positive scale, therefore gives normalized slopes $a<b<c$ with reciprocals in arithmetic progression, or equivalently $2ac=b(a+c)$. Choosing another rational branch pole gives the same normalized root shape. Conversely every positive harmonic triple gives such a branch configuration on its own rational quadratic twist. Thus the census below is independent of any finite high-rank point list.

For a primitive triple let $q/p=(b-a)/a$ in lowest terms. Positivity of $c=ab/(2a-b)$ gives $0<q<p$. Writing $a=kp,b=k(p+q)$ gives $c=kp(p+q)/(p-q)$. Put $g=\gcd(p-q,p+q)\in\{1,2\}$. Since $p$ is coprime to $p-q$, integrality forces $(p-q)/g\mid k$, and primitivity forces equality. The resulting parametrization is

$$ (a,b,c)=\frac1g\bigl(p(p-q),\ p^2-q^2,\ p(p+q)\bigr). $$

Here $p\le a$ since $p-q$ is divisible by $g$. The program enumerates all coprime parameters $p>q$ satisfying the minimum coefficient bound. As a separate control, for $a\le100$ it iterates $a<b<2a$ and tests the direct divisibility $2a-b\mid ab$, obtaining exactly the same list. The polynomial harmonic identity and direct divisibility identity are checked in `../reverse-normalization/ReverseNormalization.lean`.

Each resulting primitive model was subsequently projected on all positive integral inputs by the squarefree Pell solver. Below the smaller bound $a\le1000$ there are 3,275 primitive triples and the positive inputs were covered through $10^{60}$. Exactly seven triples have one marked input there, and the remaining 3,268 have none.

The full bound $a\le5000$ gives 19,651 distinct primitive harmonic triples, with largest coefficient 49,995,000. All 19,651 were checked through $x\le10^{40}$ with no skips. Exactly ten had one marked input and 19,641 had none. Thus **no primitive harmonic model in this minimum-coefficient range can have two positive marks through $10^{40}$**. The ten witnesses and the SHA-256 of the complete ledger are in `harmonic-summary.json`, and the compressed ledger records the individual bounds and all input/ordinate pairs.

Run `python harmonic.py 5000 models.jsonl` then `python compressed_projection.py models.jsonl replay.jsonl.gz 40 100000`. Set `PYTHONPATH=../fixed-height:../square-anchor-projection` and install SymPy. The $a\le1000$ rows in the supplied ledger use the stronger bound $10^{60}$.
