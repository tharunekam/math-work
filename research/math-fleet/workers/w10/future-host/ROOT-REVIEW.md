# Deployment review

The corrected driver reads the actual math-fleet-control legacy branch. The original planner Git blob64238cfd456f6017c3e78dbf0747b44ac0cb435d and SHA-2569afc5a4da293ce4d7ab1b859d05991da5ae164ac2262a898f2a2242767d0d03c are pinned unchanged. The workflow role is contents:read and the HTTP reader permits only GET to the named math-work repository without redirects. Planner execution has an empty environment. No control-branch write occurs in the host.

A separate verifier reran all65 offline cases and checked every listed digest. It verified that the final changes from the prior reviewed driver are exactly the predecessor-generation guard and a bounded wrapper attempt counter. The counter is never forwarded to the planner. The workflow's corresponding source pin is updated; the original guarded renewal and heartbeat hosts are untouched.

Root separately reviewed scope, postimage equality, checkpoint paths/bytes, UTC identity limits, generation maintenance, changed-ref handling, immutable source loading and the no-secret log transport. A normal no-change response preserves original decision evidence. The helper does not authenticate scheduler history; the actual caller must use its own session identity and recheck ownership at the time of the real CAS.

The current interactive run does not impersonate a scheduled successor to test the live host. Deployment is distinct from hosted execution. The first legitimate next scheduled run must preserve and report its actual run receipt before claiming success.
