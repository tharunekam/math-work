# Terminal certificates for the Erdős 19 census

The input is the ordered W632 six-line layer. Ordinary loss and palette capacity send 352 of its 4,823 representatives to the next layer. Repeating the original extension and canonicalization produces 9,563 seven-line, 46,880 eight-line, and 156,962 nine-line representatives. Of the last group, 129,404 satisfy the ordinary capacity cut. The remaining 27,558 form the input to the terminal calculation.

| Original successor layer | Missing site | Explicit five-coloring | Original exceptional row and permutation | Total |
| --- | ---: | ---: | ---: | ---: |
| Ten | 145,426 | 1,480,472 | 10,464 | 1,636,362 |
| Eleven | 1,769,155 | 37,666,064 | 328,439 | 39,763,658 |

Each two-step case extends the particular first representative with the new mask prepended. For a missing site the union omits a point of the original twelve. A five-coloring is a base-eight integer with the first row in its low digit. Re-decoding each integer and accumulating the used sites for each color checks every incidence. An exceptional row includes the exact row permutation whose sorted site-incidence columns reconstruct the archived geometry. The union of the visited archive addresses consists of all 5,401 original ten-line and 2,494 original eleven-line rows. These have verified twelve-color completions in the adjacent twelve-color-completions packet. For every one of the 27,558 parents the ordered first- and second-step outcomes determine a SHA-256 digest. The ordered list of index and digest pairs itself hashes to `f621b53e04c012a7dd863e30b027500de400312ee066da4d3407e23eb531e6bd`.

The exact filtered eighth bank has 11,127 missing-site rows, 35,386 five-color rows, and 367 archived rows. The filtered ninth bank has 21,196, 135,146, and 620. Each archived coloring passed a separate direct pairwise test on its physical lines. The eighth and ninth banks account for 20,606 and 35,484 such line assignments.

## Reproduce the banks and terminal data

Use Node 22 or newer and Python 3.11 or newer. From a checkout of the repository, acquire the original byte-for-byte source and six-row witness archive at the pinned research commit. Both inputs are authenticated again by the generators. The adjacent research directories contain the higher original archives and colorings. The terminal calculation has 28 independent chunks. Each chunk compares all its output counts and its ordered per-parent witness digest with the committed manifest.

```sh
git fetch origin research/math-fleet/w9061618
packet=research/lefttosolve/Erdos19.erdos_19/terminal-successor-certificates
research=research/lefttosolve/Erdos19.erdos_19
worker=research/math-fleet/workers/w9061618/research
revision=3736f83685c94db475d4bf31c2e4ae8490624aa8
mkdir -p erdos19-replay
git show "$revision:$worker/w632-original-enumerate.mjs" > erdos19-replay/original.mjs
git show "$revision:$worker/census-indexed/rank-6-witnesses.json.gz" > erdos19-replay/rank-six.gz
node "$packet/make-seven.mjs" erdos19-replay/original.mjs erdos19-replay/rank-six.gz erdos19-replay
node "$packet/make-next.mjs" erdos19-replay/original.mjs erdos19-replay/rank-7.json 8 erdos19-replay
node "$packet/make-next.mjs" erdos19-replay/original.mjs erdos19-replay/rank-8.json 9 erdos19-replay
python "$packet/restore-terminal-archive.py" "$research" erdos19-replay/archive
for chunk in $(seq 0 27); do
  node "$packet/terminal-witnesses.mjs" erdos19-replay/original.mjs erdos19-replay/rank-9.json erdos19-replay/archive erdos19-replay/out "$chunk"
done
```

Add `--emit` to preserve the full witness packet for every active parent as a gzipped JSON file, including the original twelve-color palette for each exceptional address it visits. The default preserves the smaller per-chunk receipts. The input model is the ordered output of the original canonicalization, while the individual new mask need not be globally canonical.

## Lean verification

The worker provides the terminal soundness sources, all generated data for original ninth representative 15, and a native workflow that builds the structural dependencies and checks its 42 first and 970 second extensions under Lean 4.33.1. Its candidate list and all successor regularity obligations are regenerated inside Lean. The computational counts above and the corresponding kernel jobs have separate verification records. A final universal Lean theorem needs all geometry, palette, and terminal coverage proofs to have passed.
