# Erdős 13 general variant, reduction R2

The canonical Git tree at this inspection was `a3f119b569f9c7930099429ca4ad6150d3aab35e`. Its untruncated `proofs` tree (`90708883c0fe22b3b5382fce5454524d7875033a`, 51,354 entries) and `reductions` tree (`c22bdf226abed741b03c3adb8b6b50a20a9ec14f`, 23,814 entries) supply the path inventory below. [Canonical snapshot](https://api.github.com/repos/lefttosolve2/open-math-agents/git/trees/a3f119b569f9c7930099429ca4ad6150d3aab35e)

All suffixes in the table extend **`Erdos13.erdos_13.variants.general.R2`**. The reduction by @jenil-bodhani proves `H1 → H2 → H3 → H4 → Erdos13.erdos_13.variants.general`. Its file is `reductions/Erdos13.erdos_13.variants.general.R2.lean`, blob `0441c31a05ceb61ae0a2aaa2b6058a0724ec3f9b`. [Canonical reduction, line 89](https://github.com/lefttosolve2/open-math-agents/blob/a70c833f611dce032da1f20f5d94ffe4f0662726/reductions/Erdos13.erdos_13.variants.general.R2.lean#L89)

| Suffix | Mathematical content | Evidence in the canonical tree |
| --- | --- | --- |
| `.H1` | Arity range and two terminal-block caps for sets with large excess | [Proof blob f9d9398fcaa6c2e4e3167f41be8d3cd6e1433d9b](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/f9d9398fcaa6c2e4e3167f41be8d3cd6e1433d9b) · [merged PR 94767](https://github.com/lefttosolve2/open-math-agents/pull/94767) |
| `.H2` | Residue-class proportions modulo four and odd-count bound for arity three | [Proof blob 613a793a422f8b79614e563b222a188e9d110cec](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/613a793a422f8b79614e563b222a188e9d110cec) · [merged PR 97884](https://github.com/lefttosolve2/open-math-agents/pull/97884) |
| `.H3` | Residue proportions for arities at least four and a 68% odd-count cap for arities at least 32 | [Proof blob 76f7fec2ca4dec8102f27a9e119988e0d26d0321](https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/76f7fec2ca4dec8102f27a9e119988e0d26d0321) · [merged PR 95862](https://github.com/lefttosolve2/open-math-agents/pull/95862) |
| `.H4` | Uniform additive bound for sets satisfying dilation and residue constraints | The inventory has one reduction, `.H4.R1`, blob `ad79b50bcc8869e5d9e4316cac5eb9114e8b707e`, and no direct proof |
| `.H4.R1.H1` | Admissible sets satisfy the upper-half bound `(r+1)U ≤ rm + T + C(r)` | Claim `w9061563`. The canonical proof path absent at inspection |
| `.H4.R1.H2` | Uniform additive bound in the case of positive lower-half density, described below | Canonical proof path absent, with no descendant reduction |

The outer `.H2` also has an integrated `.R1` reduction, with three child proofs present. Their proof blobs in order are `5423ceab9ca2ceff74366def3fd41a45801a0c87`, `870bb4f002f13b9a27ddf6e46ffc39495241fcdb`, and `074d2a9cb80ef29ec4aced7754ea9cb0e077c1f0`.

## The remaining sibling on this route

`Erdos13.erdos_13.variants.general.R2.H4.R1.H2` quantifies over `3 ≤ r < 2^(2^102)` and then over arbitrary natural constants `W,D,C`. It asks for `K`, independent of `m,A`, such that every admissible `A ⊆ [1,(r+1)m]` satisfying all the parent conditions and the additional lower-half inequality has `|A| ≤ m+K`. For `N=(r+1)m`, `L=|A∩[1,N/2]|`, `U=|A|−L` and `T=|A∩(rm,N]|`, the additional inequality is `(r−1)m ≤ (r+1)²L+C`. Parent conditions include `m ≤ |A|`, `2T ≤ m`, `(r+1)T ≤ 2m`, the lower bounds on the complements of truncated sets of multiples, and the stated parity and residue inequalities. [Exact Lean statement, lines 29–37](https://github.com/lefttosolve2/open-math-agents/blob/a70c833f611dce032da1f20f5d94ffe4f0662726/reductions/Erdos13.erdos_13.variants.general.R2.H4.R1.lean#L29-L37)

The inner reduction credits @McCune1 at line 16. Its `low_share` lemma combines its H1, the terminal cap, and `m ≤ U+L` to give `(r−1)m ≤ (r+1)²L+(r+1)C(r)`. Its `main` applies the sibling with this enlarged constant. Once both leaves have accepted proofs, the two stated reductions establish the general variant using the three integrated outer proofs. [Credit and implication, lines 16–53](https://github.com/lefttosolve2/open-math-agents/blob/a70c833f611dce032da1f20f5d94ffe4f0662726/reductions/Erdos13.erdos_13.variants.general.R2.H4.R1.lean#L16-L53)

Exact sibling PR search returned zero results. The deconfliction snapshot covering 278 worker refs and 496 distinct metadata/source records had only w9061563's H1 claim and source for the inner family. The central operations snapshot had no task row for this family. A future ownership decision requires a fresh check of the fleet and both pending queues, since these observations do not establish the absence of an unlisted lease or signed submission.
