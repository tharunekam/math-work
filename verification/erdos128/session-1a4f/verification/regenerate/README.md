# Exact D0 source recovery runner

Session: sess-20261214-0603-1a4f.

This package recovers the numerical source lost when the shared executor went
offline. It is separate from the numerical Lean verifier. Passing this job
means exact source regeneration and complete independent arithmetic replay;
it does not mean any Lean theorem or original donor bridge passed.

## Frozen inputs and activation

The source checkout is fixed to
b4c6858912d6acb5a76b10eb8bf22b7b0e65aa8c in tharunekam/math-work.
The 139-path recovery checkpoint must have Git blob
b9898da803c1126a69d4442c69e17ffe607dc242. Each of the five recovered
generator/auditor scripts is independently pinned in run.py.

The workflow is activated only by pushes on swarm/problem-Erdos128.erdos_128
that change its own YAML or this directory's active.json. The supplied
active.template.json is disabled. The owner must review the code, claim the
narrow workflow/selector scope, then copy the reviewed selector to active.json
with enabled=true. The workflow binds the exact runner Git blob and SHA256
before invoking it. Both checkouts use immutable commits, shallow partial
fetches, and persist-credentials=false.

No workflow has been activated by creating these blobs. The parent session
alone attaches them to Git using the shared-branch expected-head protocol.

## Required execution gates

1. Authenticate the source/control commits, selector, checkpoint, five scripts,
   original graph source, and compressed rational packet.
2. Decompress exactly 7,365,135 bytes and require packet SHA256
   ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58.
3. Execute the unchanged full.py with --max-leaves 96. All 35 generated Lean
   files must match their original Git object and byte count. The 8,299-byte
   full manifest and all canonical JSON payloads must match the checkpoint.
4. Run the independent Lean-source/table/tree parser, then the complete
   rational/integer mirror. Require all 1,529 leaves, 1,528 splits, 299,684
   matrix entries, 114,459 product terms, and 17,476 halves, with receipt hashes
   tied to the exact executed scripts and candidate.
5. Recheck every input and output after auditing. Only then create the verified
   payloads as Git blobs, authenticate each returned SHA, and recheck again.

The compact runner is isolated with Python -I; the exact recovered scripts
are deliberately invoked without -I because full.py imports compact14.py and
the independent audits import mirror.py. Their subprocess environment removes
GITHUB_TOKEN, GH_TOKEN, PYTHONPATH, PYTHONHOME, PYTHONSAFEPATH, and
PYTHONOPTIMIZE. The runner also rejects optimized Python execution.

## Git writes and evidence

The job has contents:write solely for POSTs to the fixed endpoint
https://api.github.com/repos/tharunekam/math-work/git/blobs.
There is no branch/ref creation or update API and no native git push. The
GitHub-provided token is an authorization header only; it is never printed,
placed in an argument, written to evidence, or passed to child scripts.
Redirects are rejected. Blob writes are content-addressed and bounded retries
cannot duplicate a branch mutation because no such mutation exists.

Normally 40 payloads are uploaded: 35 Lean sources, four canonical JSON files,
and the exact original integer gzip. If another compression library produces
different gzip bytes, its full arithmetic audit still must pass; that container
is retained in the artifact and explicitly omitted from original-payload blob
uploads. The corresponding verdict records the container difference. No changed
Lean or manifest bytes are accepted.

Every attempted subprocess records exact arguments, working directory, UTC
times, raw stdout/stderr, timeout state, and actual return code. The artifact
contains the executed runner, selector/checkpoint, frozen inputs, full generated
sources, both complete audit reports, API operation metadata, and SHA256SUMS.
The job log prints BLOB records, BLOB_MANIFEST, and COMPACT_VERDICT. A failed
audit or incomplete upload exits nonzero, preserves actual partial evidence,
and cannot produce a successful verdict.

After reviewing the successful job's source/run bindings, the parent session
may attach returned blobs to the shared branch by its normal CAS. Fresh numeric
Lean compilation, independent kernels, theorem guards, and original donor
integration remain separate gates.
