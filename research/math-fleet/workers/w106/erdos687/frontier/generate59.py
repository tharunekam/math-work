"""Find integer-checkable witnesses for the minimum splitting depth at cutoff 59."""
import json
import runpy
from functools import cache
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
model = runpy.run_path(str(HERE / 'generate.py'))
primes = tuple(model['PRIMES']) + (59,)
length = 118

@cache
def local(fixed):
    order = tuple(p for p, _ in fixed) + free_primes(fixed)
    return model['fractional'](59, length, tuple(r for _, r in fixed), order)

def free_primes(fixed):
    fixed_primes = {p for p, _ in fixed}
    return tuple(p for p in primes if p not in fixed_primes)

def split_once(fixed):
    """Find one closing prime, or one fractional witness against every choice."""
    obstructions = {}
    for p in free_primes(fixed):
        children = []
        for r in range(p):
            node = local(fixed + ((p, r),))
            if node['type'] == 'fractional':
                obstructions[p] = [r, node]
                break
            children.append(node)
        else:
            return {'prime': p, 'children': children}, obstructions
    return None, obstructions

def solve(fixed):
    top = local(fixed)
    if top['type'] == 'weights':
        return {'tree': top}
    tree, blocked = split_once(fixed)
    if tree:
        result = {'tree': tree, 'lower': top}
        if 7 in blocked:
            result['blocked_at_seven'] = blocked[7]
        return result
    for p in free_primes(fixed):
        children = []
        for r in range(p):
            extended = fixed + ((p, r),)
            node = local(extended)
            if node['type'] == 'fractional':
                node, _ = split_once(extended)
                if node is None:
                    break
            children.append(node)
        else:
            return {'tree': {'prime': p, 'children': children}, 'blocked': blocked}
    raise RuntimeError(f'More than two levels required for {fixed}')

if __name__ == '__main__':
    profiles = []
    for i, j in product(range(3), range(5)):
        fixed = ((2, 0), (3, i), (5, j))
        profiles.append({'profile': [0, i, j], **solve(fixed)})
    # The lower cover was found by the integer solver in generate.py for length 117.
    # The verifier checks each of its 117 positions independently.
    witness = [1, 2, 2, 2, 2, 2, 2, 2, 2, 18, 4, 34, 6, 10, 17, 7, 25]
    result = {'length': length, 'lower_witness': witness, 'profiles': profiles}
    (HERE/'certificates59.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
