# Independent review of the unequal-length flat-one theorem

Reviewed sources:

- `../frontier/COHERENT_FLAT_ONE.md`, SHA256
  `755b3bc8e83f781cf4e006cdacc787baf885570d1eb162f75d0b874f191d54f2`;
- `../frontier/coherent_flat_one.py`, SHA256
  `14c945bd8793622698b92b6cb2554aeadca9b3321d8de8c775cd2bbf3c7428e4`.

The finite-signature theorem and its three direct constructors pass this
independent mathematical and source review. No defect was found.

The 42-value bound is a genuine finite bound independent of all word lengths.
For maximum M=1,2,3 the possible `(first height, prefix maximum before the
first M)` pairs number 1,2,4 respectively. The end data have the same bounds;
including a Boolean multiple-maximum flag gives at most
`2(1²+2²+4²)=42`. Some combinations may be unrealizable, which only decreases
the actual number of signatures.

In the unequal-length S case, an AB prefix with a positive first-max index
has maximum equal to the shared first height. That equals AC's first gap.
Since the first height is then below the common maximum, AC's remaining
tail contains that maximum, so AB's host closes exactly. The zero-index
case hosts AC's entire copy instead. The potentially different number of
BC cuts does not enter either maximum identity.

The unequal-length U case is the corresponding suffix argument. Its endpoint
case shares the two final A cuts. The non-endpoint case has a full maximum
in AC's proper prefix and uses the shared last height for AB's remaining
suffix. Both AB and AC finish before the remaining BC suffix; no implicit
agreement of terminal clocks is used.

In the hard five-phase case, the multiple-maximum flag is essential. If AC's
suffix after its first 3 has maximum 3, AB must have at least two occurrences
of 3, so its chosen last 3 has an earlier 3 in the H3 segment. If that AC
suffix has maximum 2, the common single-maximum flag and common suffix
statistic provide AB's later 2 instead. Thus every displayed maximum is an
equality, not merely an upper bound.

All indices are local to their own pair profile. The construction uses
`1≤a`, `a+1<s<m_AB`, and `2≤q<m_AC`; it does not compare a with q. The source
loops use the appropriate AB, AC, and BC lengths independently. Their
boundary clocks are

| Boundary | AB | AC | BC |
| --- | ---: | ---: | ---: |
| After H1 | 2a+2 | 3 | 2m_BC-1 |
| After V2 and return cuts | 2a+4 | 2q+2 | 2m_BC |
| After H3 | 2s+2 | 2q+3 | 2m_BC+1 |
| After V4 | 2s+3 | 2m_AC+1 | 2m_BC+1 |

C then actually finishes before the remaining AB suffix reaches `2m_AB+1`.
B's penultimate gap is seeded before its AB span, and its final BC gap is
1; these facts make both B handoffs exact for any counts. C's two flat-one
profiles remain compatible regardless of their different lengths.

The source and prose correctly distinguish completed-profile compatibility
from causal use during an adaptive game. The finite signature alone does not
justify selecting future pivots, sharing adaptive headers, or replacing
nonconstant Y by a flat profile. This review does not certify any of those
additional steps or claim a Lean proof of the full event constructors.
