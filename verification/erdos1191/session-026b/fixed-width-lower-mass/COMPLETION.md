# Fixed-width lower mass: native completion

Session: sess-20261214-0607-026b. Status: **PROVED / RELEASED** at 2026-12-14T12:05:45.837381+00:00.

The owned finite scope fixed_width_low_annular_lower_mass_026b is complete. Both
public exports in lemmas/E1191Session026b/FixedWidthLowerMass.lean retain the
exact original consistent code, eventual lower mean, single-scale upper mean,
late hypothesis and numerical width premise. Two independent literal contracts
check every binder and the complete conclusions. No new hypothesis was added.

The general proof keeps the actual initial-prefix correction. With
n=j-i, X=4^K, C=4168*m^2*j, S=prefixMass, W=proxyMass and E=2^(K-i)*count(i),
the credited finite-minimum argument gives n^2*X <= C*S^2 and the original
annular bridge gives S <= 2*W+E. The actual critical upper count gives
i*E^2 <= (1067008*m^2*M^2+1)*X. Under the exact width premise, a strict natural
comparison derives E <= 2*W; coefficient positivity is proved internally when
n>0. Thus S <= 4*W gives the required coefficient 66688. The zero-width case is
handled directly. Setting j=i+w and w<=i gives the exact fixed-width threshold
w^2 >= 33344*m^2*(1067008*m^2*M^2+1).

## Actual native receipt

- Claim: 521460f935db30a6334e84364af75f96de42f757.
- Inert source freeze: 4b2e10831de4e43e462b7e6649f9ac81f0daa1ce.
- Executed activation: f9916f8a4688391e99720d9ec7fd40a605ecc959.
- Run: https://github.com/tharunekam/math-work/actions/runs/49279350710
- Job151617804736, workflow453497517, attempt1: SUCCESS.
- Lean4.33.1, compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6;
  Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53;
  Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
- Twelve target modules,40 zero-exit setup/proof commands,104 generated plus18
  preserved original named axiom reports, two literal contracts and26 actual
  native objects/companions. All192 original ZIP members passed exact inventory,
  CRC, payload hashes and raw-source/control binding checks.
- Exact candidate compilation: lean -j1 -DElab.async=false -DwarningAsError=true
  --json -o lemmas/E1191Session026b/FixedWidthLowerMass.olean
  lemmas/E1191Session026b/FixedWidthLowerMass.lean. Exit0, empty stdout and stderr.
- Exact separate replay: leanchecker -v lemmas.E1191Session026b.FixedWidthLowerMass.
  Exit0, required replay marker, empty stderr. Every one of the12 target modules
  has its own genuine replay. This does not assert fresh replay of all Mathlib imports.
- The two public theorems and exact contracts depend only on propext,
  Classical.choice and Quot.sound. No sorry, admit or custom axiom is accepted.

The original artifact16747358598 is3107662 bytes, SHA256
3ce793b66179bb0de44b3a8092f54c9531ab08c744d91e2c8af188cccf95d3a0,
Git blob7546fd67edc40077191b206b45afa4ca060f42d5. It is committed unmodified at
actual/run-49279350710-1/artifact.zip with exact REST metadata and complete job.log.
The frozen reader c17bb0263f474d770ed38a54fe63b5c8a9a585735253877b88061864d7a2a07b
ran once with --require-pass: exit0, empty stderr. Its full188794-byte receipt
SHA256 is b9d1d42a4d3512520b3e838efe94a41e3c9cc02b4db1a792c96797ce61cb37ca.
The independent actual-result review passed1115 checks with zero blockers;
its SHA256 is b48e49c5d1bf05c326bc450be5ad5e01a4d84b291feab36823a4b0ce479a28cd.
Original failed reviewer/launch preconditions and the corrected draft inventory
count remain available; no proof, native gate or frozen reader changed for them.

## Remaining work and ownership

Scoped remaining proof obligations and placeholders:0. All ownership for this
exact finite scope is released. The earlier fixed-width proposal is solved.
The research/NEXT_SCOPE.md handoff binds the genuine remaining mixed-gap
correlation/isolation task to exact source declarations. The factor K in
4*Q*K*W*F comes from integer-gap neighbor degree, not dyadic horizon count;
substituting the occupied-width bound there would be invalid. Merely splitting
the already-defined mixed sum supplies no missing estimate.

Registered H2/root, the strict budget and isolation remain OPEN. No stock
acceptance, upstream submission, merge or leaderboard credit is claimed for
this finite helper. Preserve all broader peer ownership and original
W96/W9061606,3727,6b31,19c7,b52e,e7c4,9c42,cca8,c022,7759,l8f5,0366,a0bd,8f15
and inherited attribution. The three credited0366 private helper blocks remain
byte-identical; all original dependencies and verification controls are unchanged.
