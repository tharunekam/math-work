from pathlib import Path
from hashlib import sha256
from itertools import combinations
from runpy import run_path
import json,sys
root=Path(__file__).resolve().parent
D=int(sys.argv[1]); name='depth'+str(D)
receipt=json.loads((root/(name+'.json')).read_text())
assert receipt['exit']==10
cnf=(root/(name+'.cnf')).read_bytes()
assert sha256(cnf).hexdigest()==receipt['cnf']['sha256']
log=(root/(name+'.log')).read_text()
literals=[int(t) for line in log.splitlines() if line.startswith('v ') for t in line[2:].split() if t!='0']
assigned={abs(l):l>0 for l in literals}
for line in cnf.decode().splitlines()[1:]:
    clause=[int(t) for t in line.split()[:-1]]
    assert any(assigned[abs(l)]==(l>0) for l in clause)
triples=list(combinations(range(15),3))
sign={tr:assigned[i+1] for i,tr in enumerate(triples)}
text=''.join('1' if sign[k] else '0' for k in triples)
def chain(t,s):return all(sign[e]==s for e in zip(t,t[1:],t[2:]))
for t in combinations(range(15),4):
    v=[sign[c] for c in combinations(t,3)]
    assert sum(x!=y for x,y in zip(v,v[1:]))<=1
assert all(not chain(t,True) for t in combinations(range(15),5))
assert all(not chain(t,False) for t in combinations(range(15),6))
def endpoint(n,s):return {(t[0],t[-1]) for t in combinations(range(15),n) if chain(t,s)}
assert not (endpoint(4,True)&endpoint(4,False))
negative=endpoint(5,False)
assert negative and not (endpoint(3,True)&negative)
assert [sign[t] for t in combinations((6,7,8,9),3)]==[True,True,False,False]
w={'anchor':6,'orientation_signs_in_lexicographic_triple_order':text,'orientation_sha256':sha256(text.encode()).hexdigest()}
bfs=run_path(str(root/'boundary-paths.py'))['produce'](w)
assert bfs['shortest_edge_count']>D
j={'searched_depth':D,'dimacs_sha256':receipt['cnf']['sha256'],'satisfies_all_input_clauses':True,'independently_verified_original_15_label_hypotheses':True,**w,'shortest_path':bfs}
(root/(name+'-witness.json')).write_text(json.dumps(j,indent=2)+'\n')
print(D,bfs['shortest_edge_count'],bfs['negative_five'],bfs['positive_four'])
