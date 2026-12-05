"""Emit kernel-checkable prefix lemmas, splitting checks to bound peak memory."""
import json
from pathlib import Path
from generate_certificate import candidate_forms

here = Path(__file__).resolve().parent
data = json.loads((here / 'phantom167772161.json').read_text())
divisor = dict(data['proper_divisors'])
rows = []

def emit(index, low, roots, num, den):
    cutoff, children = data['nodes'][index]
    lines = []
    forms = sorted(x for x, _ in candidate_forms(roots, low, cutoff))
    def advance(start, end):
        ws = sorted({divisor[x] for x in forms if start <= x < end})
        return ('.advance', end, ws)
    steps = []
    if cutoff:
        start = low+1
        for x, child in children:
            if x > start: steps.append(advance(start,x))
            steps.append(('.choose',child))
            emit(child, x, [r for r in roots if (x+1) % r] + [x], num*(x+1), den*x)
            start = x+1
        if start < cutoff+1:
            steps.append(advance(start,cutoff+1))
    term = '.tail' if cutoff else '.over'
    for data_step in reversed(steps):
        symbol,*args = data_step
        if symbol=='.advance':
            term=f'(.advance {args[0]} {args[1]} {term})'
        else:
            term=f'(.choose row{args[0]} {term})'
    for data_step in steps:
        symbol,*args = data_step
        if symbol=='.advance':
            lines.append('  apply advance_checked (by decide +kernel)')
        else:
            lines.append(f'  apply choose_checked ok{args[0]}')
    lines.append('  decide +kernel')
    statement=f'theorem ok{index} : check row{index} {roots} {num} {den} {low+1} = true := by'
    rows.append(f'def row{index} : Cert := {term}\n{statement}\n' + '\n'.join(lines)+'\n')
emit(0, 2, [], 1, 1)
output=here/'PhantomCertificate.lean'
output.write_text('import PhantomChecker\nnamespace Phantom167\nset_option maxRecDepth 5000\nset_option maxHeartbeats 0\n' +
                  '\n'.join(rows) + '\ntheorem verified : check row0 [] 1 1 3 = true := ok0\n#print axioms verified\nend Phantom167\n')
