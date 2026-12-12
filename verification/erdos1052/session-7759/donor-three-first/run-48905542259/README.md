# Donor three, first window: accepted support evidence

Session: `sess-20261211-2243-7759`. Source checkpoint:
`32355c44716fb294c5bd79569395b2b6380f1fbb`.

GitHub run [48905542259](https://github.com/tharunekam/math-work/actions/runs/48905542259)
and job `150407387157` completed successfully. Original artifact `16586182730`
is preserved without modification as `original-artifact.zip` (208765 bytes,
SHA256 `6e113eb82071deef9755768a3b783def3ba19121b4051dbeb261df4f0a1ebd82`).
The original receipt is copied byte-for-byte; `authenticate.py` independently
checks all 51 members, all 32 command streams, immutable source bindings,
actual compiled objects, strict compile settings and five named axiom reports.

Both genuine canonical reductions were built at upstream commit
`2f52d550c3075b4e38624fc69d743235682d3ccf`, using Lean 4.33.1 commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

All 16 recorded commands exit zero. The candidate and its independently
restated 3524-byte signature module both compile with warnings as errors and
empty diagnostics, then independently pass `leanchecker -v`. The exact commands,
working directories, import paths, elapsed times and raw output hashes are in
the original `receipt.json`. Actual objects are retained inside the original ZIP:

| Object | Bytes | SHA256 |
|---|---:|---|
| `DonorThreeFirst7759.olean` | 211152 | `7397a4c7437f7dce9defbca56c014dc0048665e30fba1a96db238e9c4f3b87ba` |
| `Signatures7759.olean` | 44648 | `1268843dbff60156ff64f619c263a53f36bb9ee5b0d4358365e2f892acf2c84c` |

The five reports cover `order_two_mod_three`, `three_donor_valuation`,
`three_window_product_lt`, `three_one_window_impossible`, and `registered_slice`
in namespace `DonorThreeFirst7759`. Each depends only on `propext`,
`Classical.choice`, and `Quot.sound`. The source contains no admission,
custom axiom or native-evaluation shortcut.

This closes the two owned support scopes `donor_three_first_window_7759` and
`donor_three_first_application_7759`. It preserves the original R4 telescope and
the full registered set, specialized to `q = 3`, `j = 1`, and reuses the genuine
earlier scalar bound with its original authorship. It does not prove the entire
registered R4 hypothesis or the Erdős 1052 root; stock acceptance remains null.
The two earlier failed attempts remain separately preserved and are not
reclassified by this successful replay.

Reproduce the evidence authentication from the problem-branch root:

```sh
python verification/erdos1052/session-7759/donor-three-first/run-48905542259/authenticate.py
```
