# A275656 workflow publication binding

**W4 is bound; runtime remains pending.** This separate record preserves the historical source/request review unchanged.

| Role | Identity |
| --- | --- |
| Proof source S | `664e9ad7eb46288a9344fe949067646072351a60` |
| Published workflow/request W4 | `258de12509cd6d40875ab11e3db9e1d9133ddc54` |
| W4 parent E2 | `eacf6f233dead3010452e9e76acb4d8fd169000d` |
| Actual push run | `46413906451`, reported pending |

The controller supplied authenticated observations of the push, exact request/driver/branch readback and pending run. The reviewer made no additional remote call. Local frozen request SHA-256 `a0ad36860635f0f85f4b84a4c8618da227f9e5b81a9309f43bc3bf61bf952822`, driver `ce59299ecead9722250b36a955d206bb147f9c8470ec1223471cf95b693a40c4` and unchanged workflow `ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90` still match the completed request review and prepared publication package.

S and W4 are distinct. The full proof, request and verification-key identities are retained in `WORKFLOW_BINDING.json`. This records publication and a pending run only; no job result, artifact, compiler success, accepted axiom report, PR acceptance or merge is asserted. A267861 run `46409554062` was separately reported queued and remains pending work.

No runtime invocation, CONTROL update, remote mutation or frozen-input edit occurred in this review.
