# Remaining verification packets

All three packets use the immutable Green14 source archive on math-work commit `b1fe5883a0074cd8cb7c83e687cd74edff2d3f29` and the official checker at `7d709da61b9f54d236127fe217cfd46d6ebdb04f`. The prior-evidence checkout presently pins `6e5bd371b009791f4c2caa693eaba8f593280cde`. Replace this pin with a descendant containing each needed raw receipt before launch. A future packet requires only its transitive reduction ancestors. Each prior verdict is checked against the phase where that reduction actually passed.

| Wave | Prior reductions | Remaining fresh prerequisite receipts | Reduction jobs | Proof jobs |
|---|---|---|---|---|
| 4 | 11249, 11243, 11248, 11242, 11246 | 11248, 11242, 11246 | 11241, 11245 | 11206, 11207, 11222, 11223, 11224, 11225 |
| 5 | 11249, 11243, 11242, 11241 | 11242, 11241 | 11240 | 11208, 11213, 11214 |
| 6 | 11249, 11243, 11242, 11241, 11240 | 11242, 11241, 11240 | 11239 | 11209, 11210, 11211, 11212 |

The installed packets require each listed prior raw invocation, source, accepted positive verdict, matching request and result summaries, exact historical phase tree and final theorem nonce. They start proof jobs only after all reduction jobs in that wave succeed. The previous receipt archive root contains `phase.json`, `summary.json`, and `<receipt>/` below `waveN-recheck/official-results/<run>/<receipt>/`. Use the actual evidence commit and each job’s actual run and request SHA when binding new results.

The 11229 proof retains the archived W10 handoff in wave three. It is a sibling of the remaining deeper targets. The signed rejection receipts are preserved. At filing time, refresh exact canonical paths, terminal ancestors, active owners, open-PR priority and signed queue priority.
