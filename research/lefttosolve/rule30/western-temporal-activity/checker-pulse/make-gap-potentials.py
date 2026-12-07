"""Generate concrete gap-potential certificates. Each subproof has 2,048 edges."""
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
rows = json.loads((root / 'gap-potentials.json').read_text())['potentials']
out = Path(sys.argv[1]) if len(sys.argv) > 1 else root / 'generated'
out.mkdir(exist_ok=True)

def write(name, lines):
    (out / (name + '.lean')).write_text('\n'.join(lines) + '\n')

for data in rows:
    g, sig, price, cap = [data[k] for k in ('gap', 'sign', 'price', 'cap')]
    above = 'true' if sig == 1 else 'false'
    ns = 'Rule30Gap' + str(g)
    tag = 'EasternGap' + str(g)
    masks = ['0x' + mask[::-1].lstrip('0') if any(c!='0' for c in mask) else '0' for mask in data['rows']]
    pre = ['prelude', 'import Init.Data.Nat.Lemmas', 'import EasternGapBudget', 'namespace ' + ns, 'open Rule30GapBudget (Budget value)', 'open Rule30PulseMachine (State)']
    decl = ['def V : Nat → State → Nat'] + [f'  | {h}, s => value {mask} s' for h, mask in enumerate(masks)] + ['  | _, _ => 0']
    write(tag+'Rank', pre + decl + [f'end {ns}'])
    head = ['prelude', 'import '+tag+'Rank', 'namespace '+ns, 'open Rule30GapBudget (Budget value)', 'open Rule30PulseMachine (State)']
    all_names = []
    for i in range(0,g,3):
        chunk = tag + 'Age' + str(i).zfill(2)
        lines = head.copy()
        for h in range(i,min(i+3,g)):
            lines += ['set_option maxRecDepth 8192 in','set_option maxHeartbeats 0 in',f'theorem local{h} : Budget {above} {g-1} {price} V {h} := by', '  unfold Budget', '  decide +kernel']
        if i == 0:
            lines += ['set_option maxRecDepth 8192 in','set_option maxHeartbeats 0 in',f'theorem initial : ∀ s, V {g-1} s ≤ {cap} := by decide +kernel']
        lines += [f'end {ns}', f'#print axioms {ns}.local{i}']
        write(chunk, lines)
        all_names.append(chunk)
    whole = ['prelude'] + ['import '+nm for nm in all_names] + ['namespace '+ns, 'open Rule30SharpFlipTransfer (Orbit Law bit)', 'open Rule30WindowSum (total)', 'open Rule30GapBudget (shortPairs transfer total_twice)',f'theorem gap_bound (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :', '    let b := fun i => x (a+i) z', '    let B := total (fun i=>bit (b i)) n', '    let A := total (fun i=>bit (x (a+i) (z+2))) n ≤ 0']
    whole[-1] = '    let A := total (fun i=>bit (x (a+i) (z+2))) n'
    inequality = f'A ≤ 2*B + {price}*shortPairs {g-1} b n + {cap}' if sig==1 else f'2*B ≤ A + {price}*shortPairs {g-1} b n + {cap}'
    whole += ['    '+inequality+' := by', f'  have each (h : Nat) (hh : h ≤ {g-1}) : Rule30GapBudget.Budget {above} {g-1} {price} V h := by', '    have alternatives : '+ ' ∨ '.join('h='+str(i) for i in range(g))+' := by omega', '    rcases alternatives with '+' | '.join(['rfl']*g)] + [f'    · exact local{i}' for i in range(g)] + [f'  have h := transfer {above} {g-1} {price} {cap} V initial each x law a n z','  simpa [total_twice] using h', f'end {ns}', f'#print axioms {ns}.gap_bound']
    write(tag+'Transfer',whole)
