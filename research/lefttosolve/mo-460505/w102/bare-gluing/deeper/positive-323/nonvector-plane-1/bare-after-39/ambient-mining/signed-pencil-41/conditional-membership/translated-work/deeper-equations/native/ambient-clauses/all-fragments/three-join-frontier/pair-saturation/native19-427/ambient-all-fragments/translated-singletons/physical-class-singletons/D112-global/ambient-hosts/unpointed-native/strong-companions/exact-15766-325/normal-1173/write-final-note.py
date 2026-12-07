from pathlib import Path
import json
p=Path(__file__).resolve().parent
j=json.loads((p/'complete-83.json').read_bytes())
tiers=[('Earlier 17 original markings',17,17097472,9184708),('Normal 1455',2,1733047,924421),('Normal 891',23,13562141,7265704)]
for h,pin in j['host_commits'].items():
 r=json.loads((p/f'host-{h}-complete.json').read_bytes());tiers.append((f'Normal 1173, host {h}',len(r['original_marks']),r['decisions'],r['terminal_empty_domains']))
rows='\n'.join(f'| {name} | {count:,} | {nodes:,} | {dead:,} |' for name,count,nodes,dead in tiers)
s=f'''# The signed entries at directions 112 and 889 are incompatible

For any regular translation extension of the rooted specimen 323,
\\[
D(112)=1637 \\quad\\Longrightarrow\\quad D(889)\\ne261,\\qquad
D(255)\\notin\\{{1357,1895\\}}.
\\]
Equivalently, either of those two values at 255, or the value 261 at 889, rules out 1637 at direction 112. The individual existence questions for the two sides and the broader existence problem remain open.

## Why the two signed entries determine the marked search

The original signed line with \\(D(35)=112\\) has projective support \\(\\{{35,89,112,135\\}}\\). Its hole 112 is nonshort, so its unique vector host also carries any line with direction 112. Among all 59,325 retained bare native tables, precisely two possible original support-19 tables give 1637 at 112. They have original IDs 427 and 428, the same ambient plane and the same four shorts 755, 778, 909 and 967. Their complete signs agree with the two available orientations of physical catalogue row 9068, host 105163, quadrangle 2566.

The original signed line with \\(D(15)=255\\) has support \\(\\{{15,249,255,261\\}}\\). The line of \\(D(889)=261\\) has support \\(\\{{261,889,1123,1357\\}}\\). Both contain the nonshort direction 261. Exactly two bare support-0 tables realize this possibility, IDs 4577 and 4579. They have common shorts 868, 1108, 1363 and 1369 and are the two orientations of physical row 1572, host 15766, quadrangle 325. On every retained support-0 row, 261 at 889 is equivalent to 1357 or 1895 at 255. The original-coordinate trigger and all four catalogue identifications were checked again for this result.

Fixing those native markings gives 83 physically and sign-compatible marks on the compulsory group-45 host, distributed over 16 vector geometries. The fresh initial enumeration reproduces all 83 IDs and their thirteen marked coordinates. At subsequent decisions, each already selected host must retain at least one orientation compatible with every currently selected short. Every completion would determine a path in this finite tree.

## Exact cover of the 83 alternatives

| Scope | Original markings | Verified decisions | Empty mandatory domains |
|---|---:|---:|---:|
{rows}
| Total | 83 | {j['total_checked_nodes']:,} | {j['total_terminal_empty_domains']:,} |

The final 41 markings at normal 1173 resumed 3,703 mutually disjoint original prefixes and used {j['normal1173_nodes']:,} further decisions. Across the entire proof {j['total_terminal_domains_with_unsigned_candidates']:,} terminal domains had a geometric candidate whose signed orientations all failed the compatibility checks. Each stored byte specifies which mandatory group to test. The replay independently reconstructs every admissible child from the original coordinates and signs, checks the ordered checkpoint boundaries, and confirms that the full tape ends at the final terminal. Each of the 41 new preorders also passed the separate stock JavaScript implementation.

## Consequences in original coordinates

Under \\(D(112)=1637\\), the excluded signed family of total 261 has the three arms 889, 1123 and 1357. Each of the totals 1357 and 1895 is excluded on all three arms 255, 874 and 1129. All nine cells were open in the frozen 908,233-cell D112 table. Applying these three families gives 908,242. The exact previous table and bit indices are in `D112-nine-cell-delta.json`. Conversely, under \\(D(889)=261\\), total 1637 is excluded at the three arms 112, 801 and 944. The four pairings of a native-0 table in \\(\\{{4577,4579\\}}\\) and a native-19 table in \\(\\{{427,428\\}}\\) are consequently incompatible.

From the `normal-1173` directory in the W102 checkout, `python3 replay-original-mark.py 9277` reconstructs one complete proof and checks it with stock Node.js. Supply any of the other 40 normal-1173 original IDs to check that case. The script verifies the compressed chunks, the full preorder and the three frozen input digests.

The full ledger is `complete-83.json`. Each of the four normal-1173 host commits contains the individual proof JSON and its compressed preorder chunks, plus the independent geometric and signed replay results. The seven stock Lean 4.33.1 declarations in NativeD889Exclusion.lean verify the literal covering partition, the logical consequence of the 83 empty branches, the transfer to direction 255, reciprocity and the ternary arm calculations. The per-branch numerical evidence and the hypothesis-to-catalogue crosswalk were checked by the separate replay programs.
'''
(p/'SIGNED-112-889-INCOMPATIBILITY.md').write_text(s)
