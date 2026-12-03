from pathlib import Path
import json

root = Path(__file__).resolve().parent
m = json.loads((root.parent/'generator'/'adjacency.json').read_text())
s = ['namespace A292570', '', 'def actualStart : ℕ → ℕ']
s.extend(f'  | {a} => {v}' for a, v in enumerate(m['start']))
s.extend(['  | _ => 0', '', 'def actualFinish : ℕ → ℕ'])
s.extend(f'  | {a} => {v}' for a, v in enumerate(m['end']))
s.extend(['  | _ => 0', '', 'def actualEdge : ℕ → ℕ → ℕ'])
for a, row in enumerate(m['edge']):
    for b, v in enumerate(row):
        if v:
            s.append(f'  | {a}, {b} => {v}')
s.extend(['  | _, _ => 0', '', 'def actualMasks : Masks := ⟨actualStart, actualEdge, actualFinish⟩', '', 'end A292570'])
(root/'Masks.part').write_text('\n'.join(s)+'\n')
