"""Prove every accepted 1/41 input has decimal digit sum 2 modulo 3."""
from collections import deque
from verify_centered import reversed_graph

starts,ends,incoming=reversed_graph(1,41)
outgoing={state:set() for state in incoming}
for state,preds in incoming.items():
    for pred in preds:outgoing[pred].add(state)
reached=set()
todo=deque((s,s[0]%3) for s in starts)
while todo:
    s,x=todo.popleft()
    if (s,x) in reached:continue
    reached.add((s,x))
    todo.extend((t,(x+t[0])%3) for t in outgoing[s])
answer={(s,x) for s,x in reached if s in ends}
assert answer=={((0,-210),2)}
print('trimmed states',len(incoming),'residue-labelled states',len(reached),'accepting states and residues',answer)
print('41 squared is 1 modulo 3. Thus the required odd square equals 2 modulo 3.')
