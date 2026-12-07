"""Generate a Lean proof of the all-coordinate (++-++) tetrahedron exclusion."""
from collections import deque
from functools import cache
from itertools import product
from pathlib import Path
import sys

WORD = (1, 1, 2, 1, 1)
MASKS = tuple(product((False, True), repeat=6))
COLUMNS = tuple((a, b, c, (a-b)%3, (a-c)%3, (b-c)%3)
                for a, b, c in product(range(3), repeat=3) if a or b or c)


def transforms(bits):
    a, b, c, ab, ac, bc = bits
    return [('swapAB', (b, a, c, not ab, bc, ac)),
            ('swapBC', (a, c, b, ac, ab, not bc)),
            ('swapOriginA', (not a, not ab, not ac, not b, not c, bc)),
            ('negate', tuple(not t for t in bits))]


@cache
def path_to_seed(bits):
    todo = deque([(bits, [])])
    seen = {bits}
    while todo:
        now, path = todo.popleft()
        for label, step in transforms(now):
            if step not in seen:
                todo.append((step, path + [label]))
                seen.add(step)
        if now == min(orbit(bits)):
            return now, path
    raise AssertionError(bits)


@cache
def orbit(bits):
    seen, todo = {bits}, [bits]
    while todo:
        for _, s in transforms(todo.pop()):
            if s not in seen:
                seen.add(s)
                todo.append(s)
    return frozenset(seen)


def target(bits):
    return tuple(WORD if bit else tuple(3-x for x in WORD) for bit in bits)


@cache
def successors(state):
    return tuple(sorted({tuple(w[bool(v):] for w,v in zip(state,q)) for q in COLUMNS
                         if all(not v or (w and w[0] == v) for w,v in zip(state,q))}))


def states_for(seeds):
    seen, todo = set(seeds), list(seeds)
    while todo:
        for s in successors(todo.pop()):
            if s not in seen:
                seen.add(s)
                todo.append(s)
    assert not any(not any(s) for s in seen)
    return sorted(seen,key=lambda s:(sum(map(len,s)),s))


def gen():
    seeds = sorted({path_to_seed(m)[0] for m in MASKS})
    states = states_for([target(m) for m in seeds])
    idx = {s:i for i,s in enumerate(states)}
    words = sorted({w for s in states for w in s})
    word_idx = {w:i for i,w in enumerate(words)}
    out = ['module','prelude','public import W868Draft.FiveWordFrontier',
           'public import W868Draft.FiveWordSymmetries','@[expose] public section',
           'namespace W868.FiveWord','namespace Certificate']
    for i, w in enumerate(words):
        out.append(f'def row{i} : List Trit := [' + ','.join(('.plus' if v==1 else '.minus') for v in w)+']')
    for i, s in enumerate(states):
        ch = [idx[t] for t in successors(s)]
        assert all(c < i for c in ch)
        out.append(f'def state{i} : State := ⟨'+','.join(f'row{word_idx[w]}' for w in s)+'⟩')
        term = 'empty_unreachable'
        for c in reversed(ch):
            term = f'(cons_unreachable reject{c} {term})'
        out.append(f'theorem reject{i} : Unreachable state{i} :=\n  unreachable_of_frontier ['+
                   ','.join(f'state{c}' for c in ch)+f'] (by rfl) {term}')
    out += ['end Certificate','open Certificate','']
    for bits in seeds:
        name = ''.join(str(int(b)) for b in bits)
        bstr = ','.join(str(b).lower() for b in bits)
        out.append(f'private theorem seed{name} : Excluded ⟨{bstr}⟩ := reject{idx[target(bits)]}')
    out.append('theorem all_signs (a b c ab ac bc : Bool) : Excluded ⟨a,b,c,ab,ac,bc⟩ :=\n  match a,b,c,ab,ac,bc with')
    for bits in MASKS:
        seed, path = path_to_seed(bits)
        expr = 'seed'+''.join(str(int(b)) for b in seed)
        for label in reversed(path):
            expr = f'(excluded_of_move .{label} _ {expr})'
        out.append('  | ' + ','.join(str(b).lower() for b in bits)+' => '+expr)
    out += ['','/-- The six directions of a tetrahedron cannot all have five-symbol word (++-++) up to sign. -/',
            'theorem no_tetrahedron (qs : List Column) (a b c ab ac bc : Bool) :',
            '    words qs ≠ signed a b c ab ac bc := all_signs a b c ab ac bc qs',
            'end W868.FiveWord','','#print axioms W868.FiveWord.no_tetrahedron']
    return '\n'.join(out)+'\n',len(states),list(map(lambda m:len(orbit(m)),seeds))


if __name__=='__main__':
    text,count,orbits=gen()
    Path(sys.argv[1]).write_text(text)
    print(f'{count} residual states across orientation orbits of cardinalities {orbits}')
