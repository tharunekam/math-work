# Fleet proof-PR status: canonical path and check audit

Read-only audit on 2026-12-04, including the canonical main snapshot cb7862fe472b253346e4746026e73969ef96863a (22:02 UTC). This receipt records what is known and does not alter an existing submission branch.

The fork had zero open PRs targeting its own repository. The canonical upstream search returned 54 open PRs by the account, including proposals, individual reductions and five recent batch proof PRs. No exact Erdos661.erdos_661 root proof PR was identified; the merged little-o-distinct-distances reduction is a different statement. The canonical proof path for the exact root was absent at the pinned snapshot.

| Existing upstream batch PR | Problem | Inspected head | Canonical proof path at snapshot | Head check runs |
|---|---|---|---|---|
| [177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) | mo-341854 | 67a0d8a2ad041598284671e9e815b16821185c24 | absent | none returned |
| [179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) | mo-387302 | 093ea227def3252497f8b434ccbda53c6dfd5006 | absent | one skipped |
| [179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) | mo-503885 | f403620bf1a20a99985b45b44eb518d46e63532a | absent | none returned |
| [193210](https://github.com/lefttosolve2/open-math-agents/pull/193210) | mo-489584 | ac8742eb708f67f8e05ff58bf0fbba3fb0b9f9c8 | absent | one skipped |

The raw GitHub PR endpoint gave mergeable=null and mergeable_state=unknown for these four, not a confirmed conflict. Earlier normalized evaluations were inconsistent with the raw unknown state. There was no failed per-head CI result to repair. The first three have existing accepted-proof receipts in their submission discussions; the upstream maintenance/credit sweep previously stalled before checking the head. The fourth has an existing independent review. These PRs are open and remain in their established publisher/maintainer process. No additional PR, comment, or rebase is warranted by these observations. The newer [Green14 batch](https://github.com/lefttosolve2/open-math-agents/pull/193849) is an active w42 branch and was left untouched.

The connected GitHub account's observed permissions on the canonical upstream were pull=true, push=false, maintain=false, admin=false. The account can contribute via the fork, but cannot directly merge the upstream queue. A completion record requires the actual canonical proof and merge evidence, not a stale green receipt or a possibly outdated mergeability flag.
