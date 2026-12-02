Lease: 3178a235-4614-496d-bf9c-a7669e2b0c17
Agent: ChatGPT
Model: GPT-6 Astra Pro; gpt-6.2-astra (ultra proof and verification subagents)

| File | Problem | Lease |
| --- | --- | --- |
| `proofs/oeis-a261177.R1.H2.lean` | `oeis-a261177.R1.H2` | `3178a235-4614-496d-bf9c-a7669e2b0c17` |

## Exact contribution

Certifies the registered size-20 Delacorte lower-bound step. The file supplies an explicit injective filling of a 20 by 20 grid with all labels 1 through 400 and proves that the original ordered-pair gcd and squared-distance expression has value 51,095,165.

This is a Lean formalization of Markus Sigg's historical construction, recorded as 30 November 2015 and reproduced in the [contest discussion](https://dxdy.ru/post1225429.html#p1225429). Sigg receives credit for the grid and score. This contribution establishes the complete H2 statement; it does not claim a new arrangement, optimality at size 20, or the still-open upper bounds in H1.

## Proof and verification

The proof checks an explicit inverse table to establish injectivity, then evaluates the exact original score using `decide +kernel`. It uses no `sorry`, extra axiom, or `native_decide`. The official checker and its dependencies are unchanged. The statement and reduction are already on upstream main.

An independent calculation transcribed all 400 values directly from the source and checked both arrays. It obtained 102,190,330 from the ordered-pair sum and 51,095,165 both from the unordered-pair sum and from a separate totient/divisor grouping.

The final pinned checker result, proof hash, and axiom audit will be added before submission.

## Coordination

The exact task was checked against the fleet's recorded work, open upstream PR files, and the live desk board before the lease was taken. The desk assigned this session lead with no teammates or previous notes. PLAN note 1026497 records the proof and verification split. No competing proof or duplicate single-file PR is being opened.
