# Verified localized late-annulus criterion

Session: `sess-20261214-0607-026b`.

Both scoped obligations are **PROVED and RELEASED**: `low_annulus_occupied_count_026b`
and `late_annular_good_horizons_026b`. They are finite support results for the
existing Erdős 1191 branch. The registered H2/root, endpoint isolation and
logarithmic correlation obstruction remain open.

## Mathematical change

For original assigned horizons, marks with upper endpoints in `4^i < a ≤ 4^j`
occupy only fourth-power horizons whose exponents lie in `Finset.Ioc i j`.
Their number is at most `j-i`, including empty and reversed bands. The new
concentration estimate therefore charges the exact annulus width instead of
the full initial horizon range.

The second module combines that localized charge with a0bd's verified actual
late forward-window allowance. It gives the original restricted and full
good-horizon conclusions in the same exponent annulus, under the original
consistent endpoint code, eventual lower/upper means, disjoint remote-bin
geometry and explicit strict finite numerical inequality. It retains the
literal natural square-root allowance and does not assume endpoint isolation.

`LowAnnulus.lean` proves six public statements; `LateAnnularCriterion.lean`
proves two. `ExpectedTypes026b.lean` independently states four literal
contracts, including the complete final criterion type.

## Actual native verification

- Source commit: `996d97af63af7e7c82037c411ec6dbbdf9f209cd`.
- [Successful run 49226991103](https://github.com/tharunekam/math-work/actions/runs/49226991103), attempt 1, job `151441648438`.
- Artifact `16723991110`, 4,670,661 bytes, SHA-256 `8340528c6c812517915335958533a55f71338d47a74a826779857e4f8b8b57b9`.
- Lean `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- 31 modules compiled synchronously with warnings as errors; all 97 setup/proof commands exited 0.
- 239 generated and 66 original named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
- Ten literal contracts passed, including four new contracts; 45 genuine native objects/companions were retained.
- Each target passed a separate `leanchecker -v` replay. This is target replay, not a fresh traversal of all Mathlib imports.

The new proof and contract compilation stdout/stderr are empty. The exact
compiler form is `lean -j1 -DElab.async=false -DwarningAsError=true --json -o MODULE.olean MODULE.lean`;
all full argv, cwd, environment paths, exit codes and raw streams are in the
preserved archive and independent receipt.

## Evidence and reproduction

The complete original ZIP is `runs/49226991103/artifact.zip`. Adjacent actual
REST run/job/artifact metadata and decoded job log bind it to the pushed source.
`independent-authentication-raw.json` authenticates all 421 archive members,
every source byte against Git, command and resource-exit agreement, all named
axioms and native Lean headers. Its SHA-256 is
`48d4550d590bfdc8d586ef9ef6d952ee930f29e90f87890275eb9293abeeffc9`.

Run the included offline authenticator from the repository root:

```sh
python verification/erdos1191/session-026b/late-annular/authenticate.py \
  verification/erdos1191/session-026b/late-annular/runs/49226991103 \
  /tmp/e1191-026b-independent-review.json \
  --repo . --commit 996d97af63af7e7c82037c411ec6dbbdf9f209cd \
  --run-id 49226991103
```

The first local receipt, `independent-authentication.json`, records rejection
of normalized connector metadata that omitted REST `total_count`. Fetching
the actual REST metadata resolved that evidence-format issue; no Lean source
or native run changed. Preserve that failed parser receipt alongside the
successful raw-metadata authentication.

Independent source, harness, authenticator and final native reviews are
retained. Runtime executable/archive hashes are authenticated records; those
large runtime payloads are not copied into the evidence ZIP.

## Remaining frontier

This completes the two finite prerequisites identified in the prior isolation
frontier review. The final criterion's strict numerical premise has not been
derived so as to contradict the persistent critical profile. The recorded
constant-width collision and isolation estimates still meet at
`K ≍ sqrt(N/H) * log H`; rechoosing widths/radii or averaging the same scalar
bounds supplies no missing margin. A new correlation/packing improvement is
needed. No registered stock verdict, upstream submission or merge is claimed.

Preserve all original W96/W9061606, 3727, 6b31, 19c7, b52e, e7c4, 9c42, cca8,
c022, 0366, a0bd, 8f15 and other source authorship. Only the two session-owned
claims are closed; earlier proofs, receipts and peer ownership remain intact.
