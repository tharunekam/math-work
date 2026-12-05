# Replacing one slope on the twelve five-mark examples

Keep two original coefficients and allow the third to vary independently. There is no branch-change, isogeny or contact hypothesis. Among every positive replacement coefficient through 10^200, retaining any four of the original five marks forces the original coefficient. The search with any three required marks through coefficient height 10^32 gives exactly two alternative triples. They have precisely three marks through input 10^160. Both occur in summary.json with exact ordinates.

For original removed coefficient h and marked x, the original product is a square, so the kernel of (ax+1)(bx+1) is the squarefree kernel k_x of hx+1. A replacement c works at x exactly when 1+cx=k_x u² for a positive integer u. For r<s, clearing c gives s k_r u²−r k_s v²=s−r. Divide all three coefficients by their gcd and write this as Au²−Bv²=N. The sibling inverse solver enumerates every U²−ABv²=AN with U=Au through the bound imposed by c≤H. The square-D case is finite factorization. The nonsquare case uses the proven continued-fraction criterion in inverse/README.md. Recover each c and test it against all five original inputs by exact integer square roots.

Any four of five contain two of the three smallest marks. Any three contain two of the four smallest. Thus the 108 pair systems for the first theorem and 216 for the second suffice. The solver recovers the original coefficient in each applicable pair. As a separate check, all 324 pair instances are compared to direct enumeration through coefficient 30,000. An independent Pell projection of the two alternative triples exhausts inputs through 10^160. The larger parameter in the second alternate triple is 50,555,242,668,840. The theorem leaves replacements above the specified cap and simultaneous changes of multiple coefficients open.

```sh
python3 replace.py ../published/table.json published.jsonl 200
python3 replace.py ../published/table.json keep3.jsonl 32 --need 3
python3 audit.py > summary.json
```

## All four-mark models in the two coefficient censuses

The unit-slope and nonunit censuses supply 228 different triples that have exactly four inputs through 10^100 and at least three inputs through 32768. For each one, keep two coefficients and replace the third by any positive integer through 10^25 that preserves three or more of the four marks. Every three-subset intersects the smallest three inputs in at least two positions. The 2,052 resulting pair systems have nine alternate source-to-target rows. All nine alternatives received a full Pell projection through input 10^160. Seven have three marks and two have four. The sources and their raw content hashes are listed in four-sources.json; four-summary.json includes all alternate points.

```sh
python3 four_seeds.py
python3 replace.py four-seeds.json four-keep3.jsonl 25 --need 3
python3 four_follow.py > four-summary.json
```
