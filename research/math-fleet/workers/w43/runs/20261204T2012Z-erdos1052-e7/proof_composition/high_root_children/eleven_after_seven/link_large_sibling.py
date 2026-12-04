"""Assemble chunk exclusions under the already proved Strong soundness theorem."""
from pathlib import Path
import json

root = Path(__file__).resolve().parent
plans = json.loads((root/'prime17/plan.json').read_text())['chunks']
by_id = {c['head']:c for c in plans}
result = ['import SiblingsLinked'] + ['import '+c['module'] for c in plans]
result.extend(['','set_option autoImplicit false','set_option maxRecDepth 8192','set_option maxHeartbeats 8000000',''])
ns = 'SevenHigh.ElevenLargeSibling.'
for c in plans:
    name = ns + c['module']
    holes = '['+', '.join(f'({by_id[i]["state"]},{by_id[i]["N"]})' for i in c['cuts'])+']'
    result.extend([f'namespace {name}','open SevenHigh','',
        'theorem excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :',
        f'    St P {c["state"]} [3] {c["N"]} → False := by',
        f'  refine SevenHighStrong.sharpSound C {holes} ?_ 64 {c["state"]} {c["N"]} {c["tree"]} checked'])
    if not c['cuts']:
        result.extend(['  intro X N h','  simp at h'])
    else:
        result.extend(['  intro X N h hs','  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h'])
        if len(c['cuts'])==1:
            i=c['cuts'][0]
            result.extend(['  rcases h with ⟨rfl, rfl⟩',f'  exact {ns}{by_id[i]["module"]}.excluded C hs'])
        else:
            result.append('  rcases h with '+' | '.join('h' for _ in c['cuts']))
            for i in c['cuts']:
                result.extend(['  · rcases h with ⟨rfl, rfl⟩',f'    exact {ns}{by_id[i]["module"]}.excluded C hs'])
    result.extend(['',f'end {name}',''])
result.extend(['namespace SevenHigh.ElevenLargeSibling','open SevenHigh','',
    'theorem initial_extends_thirteen {m : Nat} {P : Finset Nat} (C : Ctx P m) (s : St P [23,137,547] [3] 3) :',
    '    St P [13,11,7,5,23,137,547] [3] 14 := by',
    '  rcases ElevenSiblings.initial_residual C s with h | h',
    '  · exact h',
    '  · exact (ElevenP17C0.excluded C h).elim','',
    'end SevenHigh.ElevenLargeSibling','',
    '#print axioms SevenHigh.ElevenLargeSibling.ElevenP17C0.excluded',
    '#print axioms SevenHigh.ElevenLargeSibling.initial_extends_thirteen',''])
(root/'prime17/Prime17Linked.lean').write_text('\n'.join(result))
