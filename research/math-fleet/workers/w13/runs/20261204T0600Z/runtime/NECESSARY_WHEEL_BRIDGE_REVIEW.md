# Independent review: lifting the multiplier result to an integer interval

**PASS: the wheel implication and separately completed full multiplier
coverage yield the stated bounded integer exclusion.**
Reviewer: `/root/local_toolchain`.

The prior upstream declaration is
`OMA.R_Erdos647_erdos_647_R3.necessary_wheel` in
`reductions/Erdos647.erdos_647.R3.lean`. I read the actual cached Git blob
through `git cat-file` with lazy fetching disabled at local tree commit
`cdaa0f49331ffc5c3d264d5526e79387a888fb13`. I independently recomputed
its byte length, Git blob ID, and SHA-256:

| Identity | Value |
| --- | --- |
| Raw bytes | 16,868 |
| Git blob | `619f34e412ed0e90e4150fc5df614430fd672e63` |
| Raw SHA-256 | `d5a016c04f67f782e9238c1a52cd329847bd9daa86cd8a2eb7854ed8d08e8ae5` |
| Scout's provenance JSON SHA-256 | `b5e28ba39ea9cb4c79cc9b2bd4d9fd463ae9329257a78632a8b2be69894f895f` |

The actual theorem requires `97368 < n` and
`∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2`; its conclusion is
`360360 ∣ n`. The scout's separately recorded connector observation ties
the same blob to upstream commit `a646b50a9e4bdf9359aaad18bb3d772f484d2cc7`.
I did not repeat that external lookup or recompile the prior module. The
same pre-existing source contains `thirteen_shift_sieve` for exactly
`{1,2,3,4,5,6,8,9,10,12,18,20,24}`, and `fourteenth_shift`; its comment
also credits the thirteen offsets to Veljanoski's public GPU search. No
novelty is claimed for that family of tests. The necessary-wheel proof
itself proceeds by arithmetic residue exclusions via
`wheel_residue_impossible` and `divisor_pair_lower`; it does not invoke a
solution to the open theorem.

The hosted canonical adapter established `Good n` implies all inequalities
with `0<k` and `k≤n`. Restricting that implication to `k<n` is immediate.
`ArithmeticFunction.sigma_zero_apply` identifies the exact divisor count
at the predecessor. Therefore the prior necessary theorem applies at every
good endpoint in the proposed interval; it needs no converse and no
primality assumption.

Let `W=360360`, `a=2775002775002775003`, and `b=2775002776093294042`.
The initial block, 11 stopped-extension blocks with the separate
single-candidate follow-up, and the 53 final continuation blocks cover
every integer multiplier t in `[a,b]`. Their independent arithmetic
replay receipts all passed, with the separate factor-155 certificate and
its Lean proof resolving the frozen v2 stop. The respective review receipt
hashes are `7b1ad676f6dc5d1d2df0feb23d8919810b66cf09b94324afce24cfb680fff5b9`
(v1), `84667d313e2a604cb63dc39000632294fb6562658f7785753cf1c61c643d02e5`
(v2), and `a7d0f8df428dd393f610cce4c409e0f9ebe4784eb019df76a77560a7896beebc`
(v3). The interval holds `b−a+1=1,090,519,040` such multipliers.

The arithmetic boundary values are:

| Expression | Value |
| --- | ---: |
| `W*(a-1)` | 999999999999999999720720 |
| `W*a` | 1000000000000000000081080 |
| `W*b` | 1000000000392979440975120 |
| `W*(b+1)` | 1000000000392979441335480 |

Suppose `10^24 ≤ n < W*(b+1)` and `Good n`. Certainly `97368<n`, so the
wheel theorem gives `n=W*t` for some natural t. Since
`W*(a-1)<10^24` and W is positive, `a≤t`; the strict upper bound gives
`t≤b`. A verified rejection of every such multiplier contradicts `Good n`.
Thus the external interval inference covers the half-open integer interval
`[1000000000000000000000000,1000000000392979441335480)`, containing
392,979,441,335,480 integers. The exclusive upper endpoint is not covered
by this inference: it is the next wheel multiple.

This argument clearly separates the existing formal wheel theorem, the
hosted formal adapter, the single-endpoint formal follow-up, and the
external certificate replay for the multiplier interval. It supplies no
kernel verification of the full interval and does not settle existence
outside it.
