"""Compare the computed minimized language with the closed form for all exponents, not just finitely many inputs."""
import json,sys
from collections import deque
a=json.load(open(sys.argv[1]));model=a['minimal'];table=model['transition']
# The closed form is zero or 2^h times an odd binary word D, CD, CCD,...
# plus the special one-bit word 1. Build a recognizer for the reversed binary
# strings with arbitrary leading/trailing zero padding.
def language(d):
    if d==0:return True
    d//=d&-d
    if d==1:return True
    h=hex(d)[2:]
    return h[-1]=='d' and all(c=='c' for c in h[:-1])
expect=[[0,1],[2,3],[4,5],[3,3],[4,3],[3,6],[1,3]]
ends={0,1,2,4,6}
todo=deque([(model['initial'],0)]);seen=set(todo)
while todo:
    c,r=todo.popleft()
    assert (c in model['accepting'])==(r in ends)
    for bit in (0,1):
        pair=(table[c][bit],expect[r][bit])
        if pair not in seen:seen.add(pair);todo.append(pair)
def accepts(x):
    p=0
    while x:p=table[p][x%2];x//=2
    return p in model['accepting']
assert all(accepts(n)==language(n) for n in range(131072))
print(json.dumps(dict(raw_states=a['states'],coefficient_dimension=a['coefficient_dimension'],minimal_states=len(table),
                      reachable_product_pairs=len(seen),tested_explicit_exponents=131072,all_binary_words_equivalent=True),indent=2))
