# Preserved suffix v1 parser failure

[Run 47417252631](https://github.com/tharunekam/math-work/actions/runs/47417252631), job 145336148421, checked commit 601e613ad52ca0aa813c31f6e70b5584da03c0aa. Thirty-one prerequisite modules compiled and their 215 expected reports were valid. The new suffix module failed with five parser errors caused by the reserved identifier `matches`, followed by four dependent unknown-name errors. No theorem from the failed suffix module is counted as accepted.

The entire artifact was independently verified. The whole-request receipt check correctly failed. The nine suffix theorem names and statements were retained in v2; seven whole-identifier replacements changed `matches` to `rowMatches`. The corrected request subsequently passed in run 47420077194, with all 32 modules and 224 reports accepted; see the sibling catalog-suffix-v2 records.

Raw receipt SHA-256: 92b6a06ebd903b7c2e6836f8d3ee150959c4755eff9b6c9921253c5474277c94. Artifact SHA-256: 3ed4ed4e876c3d01b6a3e4433a78d18f961fa02dd8b3c62488527987a3261216.

This failed request is retained as diagnostic evidence. official_checked, full_root_accepted, and publication_ready remain false.
