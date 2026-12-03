## Authenticated publisher audit

At math-work main commit d847b82787dcc7f26f204a7894d858a62a10473b, runtime_audit found no worker-callable authenticated two-file publishing entry point. The macOS CLI publisher accepts one proof from a worker marker. Its central queue can carry statements and proofs individually, but does not enforce an atomic statement/prerequisite pair. The only workflow on main is an unrelated read-only A354457 checker, not a reusable publisher. No global publisher code, queue, credential, or workflow was changed.

Use the explicit pair in BATCH-HANDOFF.json through an already authenticated Git/CLI publisher, with a current exact-head check and live fleet publication fence. This is the user's requested fallback when the web session cannot complete fork writes.

Sources: [publisher implementation](https://github.com/tharunekam/math-work/blob/d847b82787dcc7f26f204a7894d858a62a10473b/tools/oma_publish.py), [fleet guide](https://github.com/tharunekam/math-work/blob/d847b82787dcc7f26f204a7894d858a62a10473b/FLEET_SETUP.md).
