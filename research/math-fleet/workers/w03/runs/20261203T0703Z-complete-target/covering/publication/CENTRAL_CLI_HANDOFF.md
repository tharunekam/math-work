# H4 publication handoff confirmation

The unmodified current `tools/oma_publish.py` from `353f0ad71e3594f3a9806bb2c31fe49398880d32` found the exact H4 proof once. It read the worker marker at `c1960aa92bec01b2a3a660f604f5fc94db5f906a` and CONTROL at `649e1cabf065aea2591546e6ce5f6bccefe5a392`, where w03's `official_checked` record was retained, its target lease was released and its publication intent was empty. The 12,554 bytes recovered from immutable `84c4aec7a7d3f602868f3d1569232d1c3784ed84` have SHA-256 `bee86a656e6b72ba80b7776fb528fbaded18c83e92c9ba99f022eca459e80fb1`.

The H4 research and publication lease are separate from the public desk heartbeat. The public desk acknowledged note 1073895 and showed an empty team in its 09:53 UTC heartbeat. Publication responsibility transferred to the authenticated central batch publisher. Future worker research uses a new run directory and preserves this marker. The installed publisher's execution, upstream PR and canonical merge were unconfirmed at this observation.

[Discovery evidence](publisher-discovery-actual.json) · [Official checker run](https://github.com/tharunekam/math-work/actions/runs/47075019958/job/144143885347) · [Transfer instructions](https://github.com/tharunekam/math-work/blob/353f0ad71e3594f3a9806bb2c31fe49398880d32/FLEET_SETUP.md)
