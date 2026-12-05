# An all-coefficient bound and enumeration from a single extra height

In the notation from `../effective-quartics/Effective.md`, suppose the squarefree parts of $1+at$ and $1+ax$ agree. Then $4Nk$ is a square $h^2$, where $m=Q^2(1+at)$, $n=P^2$, $N=mt$, $M=nt+(m-n)x$, and $k=\operatorname{sqfree}(nt(1+ax))$. Positive distinct marked inputs $t,x$ satisfy the split norm

$$(U-hV)(U+hV)=K^2,\qquad U=2Nbx+M+N,\quad K=|(m-n)(x-t)|>0.$$

Both factors are positive integers, since $U=(M+Nbx)+N(1+bx)>0$ and $U^2>h^2V^2$. Their sum is at most their product plus one, by expanding $(U-hV-1)(U+hV-1)\ge0$. Hence

$$4Nbx+2(M+N)\le(m-n)^2(x-t)^2+1.$$

This is an explicit coefficient-versus-input constraint at arbitrary height throughout this square-class branch. Enumerating the two divisors of $K^2$ gives all possible $b$ without any search cap on $b,c$. `SplitNorm.lean` verifies the norm factorization, divisibility, reconstruction and envelope.

For $a\le18$, $t\le20$, coprime positive $P,Q\le6$, and $x\le5000$, there are 8,280 normalized pencils before integrality screening. Among them 36,049 pairs were tested after the congruence conditions on $c$ (137,161 before the shortcut). Exactly 711 distinct positive coefficient triples survived, with largest coefficient 43,477,631. The complete construction produced two inputs on 704 models and three on seven. A smaller independent direct test with $a\le4,t\le6,P,Q\le3,x\le100,b\le500$ agreed on every coefficient and ordinate; its 19 certified models are in `split-control.jsonl`.

Every one of the 711 models was independently projected through $x\le10^{60}$ using the squarefree norm search with local filters. Exactly 642 had two marks, 59 had three, six had four, and four had five. All ten with at least four were then checked through $x\le10^{1000}$, with exactly the same mark sets and no skipped case. The four five-mark triples are the known models $(1,2,53)$, $(1,5,26)$, $(1,24,97)$ and $(5,24,3749)$. No model in the 711 had six marks through $10^{60}$.

Use SymPy with `../square-anchor-projection`, `../fixed-height` and `../effective-quartics` on `PYTHONPATH`. Run `python split_norm.py 18 20 6 6 5000 0 split-seeds.jsonl`. Reprojection of the supplied seeds uses `../fixed-height/run_local_fibers.py`; the ten strongest curves are additionally in the compressed thousand-digit-bound ledger.
