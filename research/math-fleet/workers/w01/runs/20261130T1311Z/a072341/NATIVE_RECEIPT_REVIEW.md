# Independent actual native receipt: A072341 H1

**PASS.** I independently bound the completed [native run 46432999445](https://github.com/tharunekam/open-math-agents/actions/runs/46432999445) to the reviewed source, actual guarded compilation and accepted official verdict. This is native helper acceptance for the registered finite H1; ordinary PR and merge acceptance remain separate.

| Identity | Exact value |
| --- | --- |
| Proof source | `5bb5bfdf032cb5ccafce45bd4d91426a91558c29` |
| Workflow/request head | `817a5425570f973d241ff65afc1ce1e0ee4b1095` |
| Actual job | `141897416496` |
| Artifact | `15387065973`, 15691 bytes |
| Artifact SHA256 | `472a375c86dc06def82ab36dd9d947df0733a99fa26a8f4b61491f224437bc0c` |
| Source SHA256 | `8af798515d4c431cc6fab749a3c206639276d4883d98b4508421a176466d2601` |
| Compiled SHA256 | `af8ccd7622e6b903438526d662eca24bec623d49f62d720cefb3d4c925f3c30d` |

Fresh API observations identify a successful first-attempt push run on the selected repository's w10 branch, with 20 successful job steps. The artifact's API digest matches the existing downloaded ZIP. All 23 members match the extracted bytes exactly, and all 22 SHA256SUMS entries pass, with no missing, duplicate or additional evidence file. I did not download another archive.

The actual 2608-byte source matches both the reviewed SHA256 and Git blob 8945da4e96ad27dedc17aa51a08c8b06c98d3913. The 2701-byte compiled input is exactly that source followed by the literal root-qualified H1 guard and the axiom-print command. The actual guard is:

```lean
example : _root_.OMA.R_oeis_a072341_R1.H1 := _root_.OMA.solution
```

Lint, original checker, import build and proof invocation each recorded a strict integer exit 0. I checked their exact argv/cwd, build-before-proof timing, and the invocation's compiled-byte hash. The complete 74-byte proof log contains one axiom report for OMA.solution, exactly propext, Classical.choice and Quot.sound; no sorryAx is present. The accepted verdict, guarded-source result and independently parsed log agree.

The provenance records both proof and checker repositories as `tharunekam/open-math-agents`, with the original checker at e191f84e…. Its three checker tool hashes and all three verifier-file hashes match the reviewed runtime. The exact lake logging wrapper and bootstrap script also match their pins. Actual Lean is 4.33.1, commit 819816b2…. All nine dependency revisions match the byte-pinned FormalConjectures manifest, including Mathlib 0df444a3…. These are the recorded pre-proof environment checks; no post-proof dependency-tree audit is claimed.

The request is byte-identical to the reviewed owner request ea487fef…. Its source head is distinct from the workflow head. I independently recomputed key 2782f2a4… and checked it across validation, provenance and result; the key is not used as a substitute for those head bindings. The actual request commit has the single parent fa9e0cf8… and exactly 22 changed paths matching the recorded validation list, including the exact reviewed operational blobs.

No blocker was found. This receipt establishes the bounded statement for 1 <= n <= 60, not the complete A072341 conjecture or a historical novelty claim. No compiler rerun, remote write, receipt relabeling or duplicate download was performed.
