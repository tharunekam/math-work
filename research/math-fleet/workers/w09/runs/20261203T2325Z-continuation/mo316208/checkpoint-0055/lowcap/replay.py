"""Replay the saved certificate bytes. Does not read the search output or modify them."""
from pathlib import Path
import hashlib
import json
from fractions import Fraction
from verify import PACKET, UPPER, traverses_all, verify

root = Path(__file__).parent
raw = (root/'certificates.json').read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'ae7b6e1b8d07c87e1acecc81a28fb8961a40846c41d0d8c9bcdcf12bcddcd5a3'
for midpoint in {x+y for x,y in PACKET}:
    assert sum((Fraction(1,x-y) for x,y in PACKET if x+y==midpoint),Fraction()) == 0
certs = json.loads(raw)
assert set(certs) == {str(t) for t in range(14,22)}
count = 0
for t in range(14,22):
    menu = certs[str(t)]['menu']
    for w in [certs[str(t)]['sample'], *menu]:
        line = ' '.join([str(t),str(w['denominator']),str(w['source']), *(f'{x},{y}' for x,y in w['arcs'])])
        independently = verify(t,line)
        assert list(independently['wiring']) == w['wiring']
    assert all(any(traverses_all(w['wiring'],u) for w in menu) for u in UPPER)
    count += len(menu)
print(f'{count} selected caps across eight phases; 720 upper bijections covered at each phase; 5760/5760 cases passed.')
