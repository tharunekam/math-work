# Mixed pairs inside one actual Pasch

In the all-cyclic case, let \(t_L\) be the number of incident planes in which the physical line \(L\) has high local Pasch degree, and let \(B\) count rooted quadrangles with two full signings. Combining the line marks with their [exact second-order marginals](pasch-mark-pair-marginals.md) gives
\[
 B\ \ge\ 6\sum_L t_L^2-429\ell,\qquad \ell=2926 .
\]
If \(B=0\), then \({\mathbb E}t_L^2\le143/2\) and \(\operatorname{Var}(t_L)\le117/4\). If all line counts are 0 or 13, at least 228,228 twice-signed quadrangles are necessary.

Fix \(S,z\) and one Pasch in \(S\). Let \(s\) count its marked lines and \(d\) indicate a second full signing. Let \(c\) count its intersecting line pairs for which both lines have marks and exactly one marks their common point. Every legal set of marks satisfies
\[
                  2s\le4+c+4d.
\]
For \(s\le2\) it holds immediately. For \(s=3,4\) and \(d=1\) the constant allowance of four suffices. For \(d=0,s=3\) the possible \(c\)'s are 2 and 3; for \(d=0,s=4\) it is always 4. The [exhaustive four-line check](mixed-pasch-pairs.cjs) tries all 256 choices on every Pasch, with the certified three-face rule and all 64 endpoint signings.

Each cyclic plane has thirteen Pasches. Their \(13\cdot6=78\) intersecting line pairs are all different; this is also checked from the explicit local line table. The sum of \(c\) over its Pasches is consequently at most \(C=\sum_{p\in S}k_po_p\), which counts all such intersecting pairs in \(S\). The sum of \(s\) is \(r+2h\): each low line occurs once, each high line three times. Hence
\[
 2r+4h\le52+C+4D .
\]
Average over the \(60\ell\) choices of \((S,z)\), set \(H={\mathbb E}h\), and use \({\mathbb E}r=78/5\), \({\mathbb E}C=312/5-4H\). This proves \({\mathbb E}D\ge2H-104/5\). Finally, \(\sum D=2B\) and \(H=(65+2{\mathbb E}t_L^2)/20\) by the [physical line count](pasch-line-variance.md). The [integer output](mixed-pasch-pairs.json) includes the complete local case table.
