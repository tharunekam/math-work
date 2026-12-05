# Complete 23-digit layer of A087597

There are **9** 23-digit triangular numbers whose adjacent-digit differences form another triangular number. The least is **11761708997091308611476**, and the greatest is **65306615029550960294001**. The least agrees with Sean A. Irvine's published 23-digit A087599 minimum. The audited A087600 record had listed greatest terms through 21 digits. The complete 22-digit layer had only the member 2240209770490429892560, giving the preceding maximum.

The full 23-digit layer consists of the 305,792,239,263 successive input indices from 141421356237 through 447213595499, inclusive. The earlier two-enumerator census established an empty 8,578,643,764-index beginning through 150000000000. The new run covered all remaining 297,213,595,499 indices in twelve disjoint shards smaller than 30 billion. The wide enumerator reused 6,250,000,008 indices from an earlier frozen archive and tested the remaining 290,963,595,491. A separately implemented enumerator freshly scanned the entire extension. Their complete hit lists agreed in every shard. Python arbitrary-precision integer square roots and decimal strings independently checked every positive.

The ordinary A087597 ranks below count zero as the first term, consistently with the published offset. Write $T(k)=k(k+1)/2$ and $D$ for the transform of adjacent digits.

| A087597 rank | Input index $n$ | Input triangle $T(n)$ | Output index $j$ | $D(T(n))=T(j)$ |
|---:|---:|---:|---:|---:|
| 139 | 153373459223 | 11761708997091308611476 | 35090685453 | 615678102798238250331 |
| 140 | 200773471296 | 20154993388223254695456 | 65444725541 | 2141506050601131234111 |
| 141 | 287096125820 | 41212092730570183399110 | 78883427201 | 3111297543527175060801 |
| 142 | 300550247303 | 45165225577097504510556 | 53875839126 | 1451303020792254141501 |
| 143 | 333098297181 | 55477237792607445421971 | 16156362676 | 130514027467301121826 |
| 144 | 333395920254 | 55576419821172461672385 | 6517386142 | 21238161065225515153 |
| 145 | 336350831661 | 56565940979691355425291 | 47147744852 | 1111454922338220123378 |
| 146 | 340704889979 | 58039911027971599755210 | 87590868533 | 3836080125226440220311 |
| 147 | 361404524126 | 65306615029550960294001 | 49720308273 | 1236054527405936275401 |

## Original artifacts and replay

“artifact-index.json” records the immutable source run, head commit, artifact ID, original ZIP length and SHA-256, and extracted JSON SHA-256 for the previous prefix, twelve extension shards, and the combined hosted summary. All fourteen original ZIPs were downloaded and authenticated. The independent verifier recomputes the scientific summary from the shard receipts byte for byte and checks the exact endpoints, lack of gaps or repeated indices, the arithmetic witnesses and the official OEIS minimum.

The original hosted comparison run completed all twelve scientific jobs and their combined summary successfully. Its separate literature-download job returned HTTP 404 on a GitHub media URL. The published table was subsequently retrieved through the official OEIS Git LFS endpoint and its 460 bytes matched the SHA-256 recorded in the OEIS repository. The dedicated final verification workflow succeeded at archive commit “7fde58e4248c139cd6904e5ea6d1f21dae3868f4”. It downloaded all fourteen original ZIPs again, matched their source digests and every extracted byte, reproduced the nine-member scientific summary, and independently authenticated the published OEIS table. [Successful hosted evidence](https://github.com/tharunekam/math-work/actions/runs/47511334711/job/145647051150)

~~~sh
python3 ../verify_layer23_sources.py .
python3 ../verify_layer23_archive.py . b087599.txt
~~~

Pass “--download” on the first command to check the original hosted ZIP contents with an authenticated GitHub CLI before artifact expiration. The full scientific JSON records remain in this directory. The neighboring “LAYER23.md” describes both enumerators and the interval-reuse protocol, and “ENUMERATOR_AUDIT.md” records the integer bounds and why their filters preserve all possible triangles.

[Earlier census](https://github.com/tharunekam/math-work/actions/runs/47499889371) · [Twelve scientific comparison shards and combined summary](https://github.com/tharunekam/math-work/actions/runs/47504493574) · [Published A087599 minimum](https://oeis.org/A087599/b087599.txt) · [A087600 source record](https://github.com/oeis/oeisdata/blob/main/seq/A087/A087600.seq)
