# Independent original profile artifact diagnosis (2026-12-06)

- Original run: 47646080334; artifact 15991674396.
- Retrieved ZIP SHA-256: e7a18386e2f5a5beb8382f5b6507b5dbf8f288a2800c1b0b9e1050f057545bf0 (matches expected).
- private-profile.log: 12,288 bytes, SHA-256 f659c692f10c9372316aeb80cf2f07dd9b6a37b253eae085078a06a5cb47ccf3.
- Parsed all stored lines: 32 complete JSON records (1 error, 31 warnings), followed by truncated JSON record 33 (437 bytes). The complete stored member was read; it ends mid-record, not a complete compiler transcript.
- First actual error, raw record 1: ProfileFinite43.lean:116:56–58: unexpected token '∧'; expected term.
- Records 2–3: declaration uses `sorry`, at 2526:13–18 and 2523:8–14. These are compiler diagnostics, not proof acceptance. Records 4–7: unused simp arguments Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range at line 2526. Remaining complete records are unused/unreachable tactics in lines 2528–2570.
- diagnosis.json explicitly reports checker_equivalence=false, exit=1, 257 markers, 41 entered. Last entry: source_line 2706 set_option maxRecDepth 32768 in, immediately after private def s0 at 2705 (Branch61Compact namespace begins 2682).
- Original profile-journal.txt: at 14:25:44 UTC the unit was OOM-killed, Lean PID 6689 SIGKILL, CPU time 52.219s.
- The first parse error predates the OOM. Inspect the profiling transform around line 116 before interpreting subsequent warnings as errors in the untouched original candidate. This artifact cannot establish that the original candidate has the same parse error, nor does it establish the absence of further errors.
- Extraction job 47666056955 was queued when independently checked. No duplicate checker launched. This is a scoped diagnostic for the existing W406 owner, not a stock verdict or new filing.
