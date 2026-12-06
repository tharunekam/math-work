# Adding even one net block requires displacing at least seven present blocks

In each of the two [133-block direction packings](../README.md), retain all 26 physical three-secants with their six assigned direction labels. If the packing is enlarged to any size of at least 134, at least seven of its other 107 blocks must be discarded. This applies to partial packings without exact degree requirements. For a full design the stronger [completion bound](../completion-obstruction/README.md), combined with the [exterior degree result](../../exterior-completion/README.md), already forces eight tangent and eight exterior deletions.

A new six-block may meet the section in zero or one point, because the twenty-six fixed secants already cover every pair in the section. Give the six-block its set of owners, namely the old blocks containing a pair of its points. Its owners must all be displaced. The verifier enumerates six-subsets in increasing order and stops a branch as soon as a fixed secant, a second section point or a seventh distinct old owner is required. Original blocks are omitted from the new-block candidates. Omitting and then restoring such a block amounts to retaining it.

Suppose an enlargement were possible with at most six deletions. Treat the owners of each new block as a hyperedge. Restrict to the old blocks actually needed by at least one new row. If the new rows outnumber the deleted ones, at least one connected component of this hypergraph contains more new blocks than old blocks. Each such owner set can be built from one candidate's owners by repeatedly adjoining an intersecting candidate's owners. The verifier enumerates every union obtainable this way with at most six elements. For each union it gathers every new candidate whose owners lie in that union. If there are enough candidates to improve, it exhaustively tests whether more mutually compatible new blocks than owners can be selected. Two six-blocks are compatible exactly when they share at most one direction. The search allows overlaps of one point throughout.

| Count | Source design 2 | Source design 3 |
|---|---:|---:|
| New six-blocks requiring at most six deletions | 59,897 | 58,447 |
| Connected owner sets of size at most six | 117,818 | 108,262 |
| Owner sets with enough candidate rows before pair testing | 3,075 | 2,533 |
| Largest candidate pool for one owner set | 30 | 22 |
| Improving selections | 0 | 0 |

The same calculation enumerates all deletions at smaller distances: neither packing admits even a single new block whose only owner is a single old row. The witness files remain fixed by this test. The existence of a larger compatible packing after seven or more changes is open. Run `node verify.cjs` in this directory and compare the result with [receipt.json](receipt.json). The program reads the two complete, labelled packing files one directory above.
