# Pattern V7: explicit array lookup arguments

**Uncompiled preparation.** The full 26-report Pattern module, the new L8 diagnostic and the full 191-report bridge remain unaccepted. This isolated source changes exactly one API application in `transposeRaw_parity`; every other source byte is preserved from frozen V6. Its inherited V5 module comment is historical.

## Genuine failure and exact mapping

Run 47293756565, job 144908174897, at commit `53c51c86e3cf6b346d09964cd205bb10044e0074` produced one compiler error in `PatternPrefixKReview` at line 842, columns 38–57: Lean failed to synthesize `GetElem? Nat Nat ... LT.lt`. Those columns select `getElem!_pos _ _ hi`; the same application occurs at line 834 of full V6. The exact failed K source and cut construction are retained so that the mapping is auditable.

K exited with code 1 after 33.227800108 seconds under its unchanged 180-second cap. `stopped_for` is null and all recorded memory-event counters are zero. Geometry and PhysicalSymmetry account for all 60 reported declarations; no K declaration is credited. This failed elaboration is not evidence of improved resource behavior.

The exact receipt, complete-artifact integrity record and result analysis are included as small references. The recorded artifact is 690,508 bytes with SHA256 `9104de7de2c337d926b02f9abacb956fbcd19754b83f5da86806cea94a46faf4`; no ZIP is copied or rechecked here.

## Minimal change

The application becomes `getElem!_pos (Array.ofFn f) j.val hi`. The explicit array fixes the collection type and the explicit index fixes its Nat index type. The existing proof `hi` already states `j.val < (Array.ofFn f).size`. This matches the argument shape in the cached Array API example and in the unchanged parity certificate.

The source grows by 17 bytes; the fifth proof-body region changes from 623 to 640 bytes. All 26 theorem statements/reports, literal data, definitions, imports, options and the generic lookup structure remain unchanged. There are no new public helpers or finite decisions.

## Required next check

The next request is an exact eight-statement prefix ending at `transposeIndex_no_fixed`, renamed to `Packing35.PatternPrefixLReview`. Geometry23 + PhysicalSymmetry37 + L8 requires all three modules and all 68 reports, with the unchanged 180-second prefix cap. A full 191-report retry remains blocked until this bounded gate genuinely succeeds.

Independent review and `verify_static.py` are source/provenance checks only. No Lean, solver, network, controls, leases or old frozen files are used or changed by this preparation. No kernel acceptance or runtime bound is claimed.
