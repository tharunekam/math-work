# Pure representative comparison: explicit scalar argument

Native run [49085022340](https://github.com/tharunekam/math-work/actions/runs/49085022340/job/150988363747), source `c44a553f07f2ed22b4f2af0495fa3c6ad20111e2`, reached the candidate at 2026-12-13T08:28:53.6757731Z. All 139 preceding pass records exactly match run 49079661841. The candidate compile failed at line 73 with `Unknown constant Submodule.mem_bot.mp`. No declaration audit ran for this module; no new theorem credit.

In the pinned Mathlib [Submodule/Lattice.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Submodule/Lattice.lean) the scalar argument is explicit, as confirmed by the same file's use of `(mem_bot R).mp hx`. The submodule in this argument is over ℂ. Replace only the failing line with:

```lean
    have he : u = 0 := (Submodule.mem_bot ℂ).mp hm
```

This handles components whose total degree is not 2*k: by hzero, membership in Q a b is membership in the zero submodule, hence u = 0 and u belongs to the registered test span. No theorem type, hypothesis, manifest, import or verification setting changes. Failed source `66800af7750735638681f5088551598835d828b9`; repaired candidate `b5a4101e73f627a2da33f386193981a690112c07`. The repaired full source is not verified until compilation and axiom audit complete.

Native ZIP artifact 16665167017 (39145 bytes) was downloaded and inspected, matching its advertised SHA256 and passing CRC integrity. Parsed receipt binds 140 modules, of which 139 pass, and 347 commands, 346 successful. See `research/lefttosolve/wp-hodge-conjecture/receipts/49085022340/native-receipt.json`. This is archive verification, not a second kernel execution. No local Lean executable was found.

W390 remains MERGED per signed receipt 51395 and archived landing commit eed28a068149dc11b98e6a2eeb587de8f01b4ca1. Fresh canonical reads for both W390 and H2 returned 429; site receipt and H2 pending endpoints inaccessible. H2's repaired proof 9831cb8d80bdf16b753c43f948796d0502a3d813 remains stock accepted, not a fresh external landing. No duplicate submission or new claim; preserve separate census baselines.

Remaining: complete native replay, actual pure harmonic representatives and period comparison, geometric Hodge decomposition and Poincaré pairing, singular support, rational lifting and divisor realization.
