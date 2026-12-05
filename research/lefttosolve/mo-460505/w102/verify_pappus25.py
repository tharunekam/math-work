"""Compare the Lean arrays against the published GAP object and recheck every witness.

Run with the downloaded 2-25-4-1.des as the first argument and the local
Pappus25.lean as the second. This uses no external Python packages.
"""
import ast
import hashlib
import itertools
import re
import sys
from pathlib import Path

design_bytes = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(design_bytes).hexdigest() == 'e470e58404f14c18ced5ae04b7d21453ae64771012d40a67f35ad2f2dde60fd4'
lean = Path(sys.argv[2]).read_text()
designs = [ast.literal_eval(s) for s in re.findall(
    r'blocks := (\[.*?\])\s*,\s*isBinary', design_bytes.decode(), re.S)]
assert len(designs) == 18
for number, blocks in enumerate(designs, 1):
    assert len(blocks) == 50 and all(len(set(b)) == 4 for b in blocks)
    assert {p for b in blocks for p in b} == set(range(1, 26))
    join = {tuple(sorted(pair)): set(b) for b in blocks for pair in itertools.combinations(b, 2)}
    assert len(join) == 300
    suffix = f'{number:02d}'
    encoded = re.search(r'def blocks' + suffix + r' : List Nat :=(.*?)theorem',
                        lean, re.S).group(1)
    assert list(map(int, re.findall(r'\d+', encoded))) == [sum(1 << p for p in b) for b in blocks]
    def line(a, b):
        return join[tuple(sorted((a, b)))]
    pappus = re.search(r'theorem design' + suffix + r'.*?violates_of_witness _ ⟨([\d, ]+)⟩',
                       lean, re.S).group(1)
    a,b,c,x,y,z,u,v,w = map(int, pappus.split(','))
    assert len({a,b,c,x,y,z,u,v,w}) == 9
    assert c in line(a,b) and z in line(x,y) and x not in line(a,b)
    assert line(a,y) & line(b,x) == {u}
    assert line(a,z) & line(c,x) == {v}
    assert line(b,z) & line(c,y) == {w}
    assert w not in line(u,v)
    desc = re.search(r'theorem desargues' + suffix + r'.*?violates_of_perspective _ ⟨⟨([\d, ]+)⟩, (\d+)⟩',
                     lean, re.S)
    a,b,c,x,y,z,u,v,w = map(int, desc.group(1).split(','))
    o = int(desc.group(2))
    assert len({o,a,b,c,x,y,z,u,v,w}) == 10
    assert c not in line(a,b) and z not in line(x,y)
    assert x in line(o,a) and y in line(o,b) and z in line(o,c)
    assert len({frozenset(line(o,i)) for i in [a,b,c]}) == 3
    assert line(a,b) & line(x,y) == {u}
    assert line(a,c) & line(x,z) == {v}
    assert line(b,c) & line(y,z) == {w}
    assert w not in line(u,v)
print('All 18 published block tables, 18 Pappus witnesses, and 18 Desargues witnesses verified.')
