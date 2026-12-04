# Hosted official-check infrastructure smoke

This packet checks an existing accepted proof only to establish that this worker can acquire the pinned Lean runtime and run the unchanged official checker. It makes no new mathematical claim, creates no proof submission, and preserves the canonical credit to anmolspace for oeis-a141849.

The local execution sandbox cannot initialize because the filesystem is exhausted. This workflow uses a fresh hosted runner in math-work, contents:read permission, immutable source/runtime pins, and a complete raw receipt. It does not change upstream validators or submission-fork Actions.

The accepted proof and its single statement are copied byte-for-byte from canonical snapshot a2f0b95f9b7feb87eed6446e63c19ad63a050344. That is an explicitly historical official checker snapshot with the observed current Lean/Formal Conjectures pins. A genuine candidate must refresh the exact upstream checker/base inventory before its final check.

The original verify.py blob19033486cf2d715770470fe9f608583333422ede remains unchanged. Its ordinary candidate entry point rejects a target that already has a canonical proof. The separate smoke.py entry point is restricted to this existing canonical proof and reports infrastructure success only. Both paths preserve exact input identities and checker evidence.

The trigger pointer binds the manifest SHA256. The workflow runs only for its own source or pointer changes on research/math-fleet/w23. All Actions are pinned. Runtime acquisition, checker execution, and job lifetime are bounded. Raw verdict, stdout/stderr, commands, exit status, Lean version/compiler hash, source and policy hashes, and request evidence are preserved in a workflow artifact and receipt output.

Current status: prepared and independently statically reviewed; execution is pending the commit that introduces this packet. No successful runtime or new-proof receipt has been claimed.
