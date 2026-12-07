At canonical commit `1789ce62c01b9e126bdc1332eda9fa4dd79173a1`, the quartic BSD step now has a proof by @PhantasticUniverse, added at `21edccdfbd680587a5a45ee87bd2fe43f341ddd0`. The two files in this PR therefore have different publication roles.

| File | Current disposition |
| --- | --- |
| BSD quartic proof | The existing canonical proof measures 31,581 normalized characters (blob `063e48924a3f241d5891c1a92fdded2b2efef077`). This PR's unchanged proof measures 12,613 (blob `986a25b34bac686eb721ba8d58cfa74c86b5d770`). The reduction of 18,968 characters meets both thresholds in `tools/prooflen.py`. The earlier contributor retains their original proof credit. |
| `reductions/oeis-a154258.R1.H2.R1.H2.R1.lean` | This exact reduction path is absent from the same canonical commit. The submitted blob is `477cf6600da046c1543d55c1a7f18badc7afef40`. |

The original stock-checker receipts in the PR description bind both files to head `86e9f04e5a0c3f641c21a162e0dff4abc65cd71d`. This comparison concerns the existing submission.
