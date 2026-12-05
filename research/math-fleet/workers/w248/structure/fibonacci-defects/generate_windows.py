"""Generate stock-Lean dual proofs of optimal finite Fibonacci window bounds."""
from pathlib import Path
import json
import sys

dest = Path(sys.argv[1])
dest.mkdir(parents=True, exist_ok=True)
fib = [0, 1]
for i in range(68):
    fib.append(sum(fib[-2:]))
widths = [*range(2, 25), 32, 48, 64]
order = []
for width in widths:
    a, b = fib[width], fib[width+1]-1
    weights = [b*fib[i+1]-a*(fib[i+2]-1) for i in range(width-1)]
    final = a-weights[-1]
    assert min(weights) >= 0 and final >= 0
    terms, steps = [], []
    for i, weight in enumerate(weights):
        if not weight:
            continue
        terms.append(f'({weight}*(x{i+1}+x{i+2}-x{i}))')
        steps.append(f'Int.mul_nonneg (a := ({weight} : Int)) (by decide) (by omega : 0 ≤ x{i+1}+x{i+2}-x{i})')
    if final:
        terms.append(f'({final}*x{width})')
        steps.append(f'Int.mul_nonneg (a := ({final} : Int)) (by decide) hend')
    nonneg = steps[0]
    for step in steps[1:]:
        nonneg = 'Int.add_nonneg ('+nonneg+') ('+step+')'
    hypotheses = [f'    (h{i} : x{i} ≤ x{i+1}+x{i+2})' for i in range(width-1)]
    proof = [
        'prelude', 'import Init.Omega', '',
        'set_option maxRecDepth 10000', 'set_option maxHeartbeats 2000000',
        'namespace MO515077.FibonacciWindow', '',
        f'theorem width_{width} ('+' '.join('x'+str(i) for i in range(width+1))+' : Int)',
        *hypotheses, f'    (hend : 0 ≤ x{width}) :',
        f'    {b}*x0 ≤ {a}*('+'+'.join('x'+str(i) for i in range(1,width+1))+') := by',
        '  have hsum : 0 ≤ '+'+'.join(terms)+' :=',
        '    '+nonneg, '  omega', '',
        f'#print axioms width_{width}', 'end MO515077.FibonacciWindow', ''
    ]
    module = 'FibonacciWindow'+str(width)
    (dest / (module+'.lean')).write_text('\n'.join(proof))
    order.append(module)
(dest/'window-order.json').write_text(json.dumps(order))
