# Bounded independent Q7 cap computation

This request runs three disjoint searches for the missing upper boundary of the seven-strand Q packet. It is research for the full original MO316208, not a solution or a submission.

* Pure high caps at C=90 and C=94: unrestricted exact reciprocal-residue SAT, seed2718, 1200 seconds per case.
* Caps containing at least one high-to-fixed-low bridge: C=74,82,90,94 and allowed lifts up to95, CP-SAT seed7302, 2400 seconds. Each case records whether its low-label domain is complete or explicitly bounded at40. Local agents own other center/seed searches.

The three jobs have read-only repository permission, no publication authority, and no lease-renewal authority. The guard checks the existing w09 run, worker generation17, target generation1 and both expirations before execution and every30 seconds. A changed, expired, unreadable, or released claim stops the solver process group. All jobs are bounded by45 minutes including setup.

The source manifest binds the complete Python dependency set. The workflow reuses pinned checkout and upload-artifact revisions already used by this repository. The receipts record the actual solver version. Final artifacts contain exact rational witnesses, raw degree covers and bounded search logs. A candidate must still pass independent assembly, full original Lean formalization, and the unchanged official checker before any submission.

No modification of the legacy coordinator or submission fork is part of this request. Only a push changing this request file on research/math-fleet/w09 triggers this workflow; later ordinary research checkpoints do not retrigger it.
