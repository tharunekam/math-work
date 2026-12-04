# McCranie prime restrictions and source-selection records

McCranie’s conjecture remains open. These manuscripts give necessary conditions for odd $k\ge3$ and a solution of $k\sigma(n)=(k+1)n+k-1$, where $\sigma(n)$ is the sum of the positive divisors of $n$.

| Prime order | Result |
| --- | --- |
| $q<p<r$, $n=q^9p^4r^2$ | Every solution satisfies $(p-q)^2>q$. The argument covers both size alternatives for $r$ and uses the earlier bounded exclusion for $q<1024$. Wider prime gaps remain open. [Manuscript](mccranie-euclidean-independent/smallest-near-diagonal.md) · [Independent review](mccranie-euclidean-independent/smallest-near-diagonal-root-review.md) |
| $q<p<r$, $n=q^9p^4r^2$ | Every solution also satisfies $q\nmid 2r+1$. The two size alternatives for $r$ give separate congruence contradictions, with no upper bound on the pair remainder $\ell$. The simple-root case remains open. [Manuscript](mccranie-euclidean-independent/smallest-singular-exclusion.md) · [Independent review](mccranie-smallest-singular-independent/review.md) |
| $p<q<r$, $n=p^4q^9r^2$ | Every solution satisfies $q\nmid 2r+1$. Thus a solution of the quadratic congruence would require a simple root modulo $q$. The existence of such a root satisfying the full equation remains open. [Manuscript](mccranie-residual-review-20261203/middle-singular-exclusion.md) · [Independent review](mccranie-singular-independent/review.md) |

## Reproducing the finite checks

From this directory run the following commands with Python 3. The author’s program uses the standard library. The independent program also uses SymPy. The recorded replay used Python 3.12.16 and SymPy 1.14.0.

```bash
python3 -I -B mccranie-residual-review-20261203/verify_middle_singular.py
python3 -I -B mccranie-singular-independent/verify.py
```

The two programs cover the finite part of the middle-order singular-root proof for $5\le p<100000$ using different enumerations. Both give 2,823 filtered candidates and zero cases of the necessary divisibility by $q^2$. The independent replay also shows that every candidate fails divisibility by $q$. The manuscripts supply the analytic estimates and the proof that the finite checks cover the remaining inputs. [Author’s recorded output](mccranie-residual-review-20261203/verify_middle_singular.log) · [Independent recorded output](mccranie-singular-independent/verify.log)

The two smallest-order proofs are written arguments. Their reviews give the strict inequalities and identify the inherited finite exclusion below 1024. The smallest-order singular exclusion adds no new enumeration. The manifest records each source digest, staged digest, and citation edit. [Manifest](MANIFEST.json)

## Source selection and duplicate work

The dated campaign index groups 25 priority intake records by source statement and alias. It includes 66 historical coordination keys from the cited snapshot. These records document earlier selection, activity, and possible overlap. Current availability or ownership requires a fresh check. [Campaign exclusion index](prize-scout-readonly/new-intake-20261203/campaign-exclusion-index.json)

Shallit’s BCTCS 2014 Problem 9 was previously selected as `research-shallit-bctcs2014-9`. Keep that existing ID on hold for any future recovery or handoff. The external shorthand `shallit-9` names the same problem.

For Kimberling 13.1, the sponsor lists $25 for a proof and $20 for a counterexample. Under the terms for solutions after 1 January 2025, the award goes to the OEIS in the solver’s name. Other investigators reported work on this exact problem in October and November 2026. Their dated reports document overlap, and sponsor acceptance remains unverified. [Statement, terms, and activity sources](prize-scout-readonly/new-intake-20261203/kimberling-13-1-source-audit.md)
