# Pattern normalization V3: explicit kernel reduction

**Status: frozen source preparation; V3 has not run in Lean.** The only executable change from V2 is fourteen replacements of `decide` with `decide +kernel`. All 24 statements, every definition and literal table, the existing structural representative proofs, fourteen progress checks, and twenty-four requested axiom reports remain unchanged.

## Actual failure evidence

Hosted run `47263446052`, job `144808253572`, evidence commit `7262075ba324965594048b333ca6dc12f2a30f4e`, tried exact V2 source SHA256 `edecf966208d136bc33127c89062fd1e220c63fcc13d9ab2012b13e0326ad8b9`. Eleven modules compiled and the diagnostic audit reported 165 allowed-axiom results. Pattern exited **-9 after 212.98909539599998 seconds**, with `stopped_for: null`, a 900-second timeout, no compiler errors, and empty stdout/stderr.

The recorded cgroup memory counters changed during that module from `max=0, oom=0, oom_kill=0` to `max=77, oom=1, oom_kill=1`. This supplies concrete memory-exhaustion/kill evidence. The exact declaration responsible remains unidentified: the empty output does not establish that the first progress marker was never reached.

The genuine recovered receipt is 55,498 bytes, SHA256 `54da1d75fb2f0567a49c8c397649695ffe464a918b3aea1ea5339c0c39c5e762`. The preserved zero-byte compiler outputs were extracted from the actual downloaded artifact. Root's artifact review records ZIP SHA256 `39eb03e450e70e94f41c1ac5a40f98399fff273b92bf2ff453141bec429043b3`; this packet does not duplicate the full archive.

## Why this mode change targets resource use

The actual pinned Lean implementation is preserved in `reference/Lean-Elab-Tactic-Decide.lean`, fetched through a normal, authorized GitHub connector read from:

`leanprover/lean4@819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Elab/Tactic/Decide.lean`

Its SHA256 is `99e84ce67778157e77d7261aa25b64ed72da16e9d1f60031cf2aa26f5ea6ee68`.

The default `doElab` implementation first reduces the complete decidable instance with the elaborator's `whnf`. It then discards that computed proof and supplies a compact proof that the kernel recomputes. The `doKernel` branch instead passes that compact proof to a synchronous `mkAuxLemma` call. The implementation documents its type-indexed cache and reuse of the already checked auxiliary theorem. The option therefore removes the additional elaborator reduction and proof allocation from these finite decisions.

This is the normal trusted kernel branch. It does not call the separate native decision branch, introduce a new axiom, skip kernel checking, weaken a proposition, or change a runtime limit. The standard downstream axiom reports still audit each public theorem transitively. The tactic may create internally generated checked auxiliary lemmas, as its pinned implementation specifies; no additional user-named helper declaration or audit-report request is added.

The module retains all V2 structural proofs and finite data. No further chunking, alternative certificate, theorem removal, timeout increase or memory-limit change is bundled into this repair. The next actual hosted compile will determine whether the resource issue is resolved; no speedup, memory reduction or kernel acceptance is claimed from this source review.

## Integrity check

```sh
python3 -B c3333-pattern-normalization-review-v3/verify_static.py --check-manifest
```

The checker verifies exact source/reference hashes, all 24 declarations and reports, fourteen mode substitutions, unchanged executable code after reversing precisely those substitutions, identical definitions/literal tables, preserved diagnostics, and the real failed-run binding. It never runs Lean, a solver, or any network operation. Earlier sources, hosted packets, source policy, runtime limits, leases, STATE and CONTROL remain unchanged.
