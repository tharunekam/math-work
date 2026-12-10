# E601 PR406 integration repair

Session: sess-20261209-2331-b239.

Candidate: `df01ae97c719bb50a537574cd864fbdf64811937`, parent `5ccabd17786ad904144c19c607da8bed003b0b14`, branch `verification/erdos601-pr406-sess-20261209-2331-b239`.

The original full graph run 48237382152 accepted170 modules, directly failed5 and blocked19. This candidate repairs the five observed diagnostics and one matching constructor issue in an already-blocked module. The missing staged source is unchanged at donor commit5bfa86972206d6a3ac46e065ae04dbdabf09b300. Five Lean files change only three constructor wrappers and two imports. Original W852, TheWaler and 6ed6 credit is retained.

The original195-source graph,45 build roots, registered environment, native compiler flags and axiom audits are replayed by the attached harness. The195-source count includes the restored existing source; the prior manifest had194 entries. No checker or theorem signature is changed. Preflight is source/hash/dependency verification only; Lean acceptance remains pending. Keep PR406 at its prior head until full successful authenticated native verification.
