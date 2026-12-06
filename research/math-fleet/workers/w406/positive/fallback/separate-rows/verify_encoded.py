"""Independently reopen the Lean row literals and verify all source states, child links, charges and divisors."""
from fractions import Fraction as F
from pathlib import Path
import hashlib, json, math, re, sys

root=Path(sys.argv[1])
j=json.loads((root/'joint-table.json').read_text())
src=(root/'Direct61.lean').read_bytes()
def array(name):
    return re.search(r'private def '+name+r' : Array ℕ := #\[(.*?)\]', src.decode(), re.S)[1].replace('\n','').replace(' ','').split(',')
atoms=list(map(int,array('atoms')))
divisors=list(map(int,array('divisors')))
codes=list(map(lambda w:int(w,16),array('records')))
assert len(atoms)==len(set(atoms)) and len(divisors)==len(set(divisors))
donor={}; required={}; all_roots=[]; expected={}
for tag in ('zero',):
    prices=json.loads((root/f'{tag}.prices.json').read_text())
    facts=json.loads((root/f'{tag}-composites.json').read_text())
    assert len(prices)==len(facts['witnesses'])
    for row,item in zip(prices,facts['witnesses']):
        s=row['state']
        assert item['state']==s
        key='/'.join(map(str,[s['l'],s['b'],s['D'],*s['X']]))
        donor[key]=row
        required[key]=list(map(int,item['needs']))
    expected[tag]={'subsets':facts['subsets'],**facts['composite_demand']}
allstates=[]; indegree=[0]*len(codes); terminals=0; priced=0; edgecount=0; obligations=0
for i,word in enumerate(codes):
    def read():
        global word
        acc=0
        for shift in range(0,224,7):
            b=word%256;word//=256
            acc+=(b%128)<<shift
            if b<128:return acc
        raise ValueError("unterminated field")
    level,power,n=read(),read(),read()
    D=2**power
    xs=[atoms[read()] for _ in range(n)]
    b=max(xs);key='/'.join(map(str,[level,b,D,*xs]));allstates.append(key)
    assert level>0 and len(xs)==len(set(xs))
    z=read()
    if not z:
        assert key not in donor and D>=6*math.prod(xs) and word==0
        terminals+=1
        continue
    H,e,M=read(),read(),2**read()
    rate=(2*M+H-2)//(H-1)
    costs=[read()+rate for _ in xs]; ds=[divisors[read()] for _ in range(read())]
    children=[read() for _ in range(read())]
    assert not word and all(c<i for c in children)
    edges=[allstates[c] for c in children]
    for c in children:
        assert int(allstates[c].split('/')[0])+1==level
        indegree[c]+=1
    r=donor[key]
    assert (z,H,e,M,costs,edges)==(int(r['z']),int(r['H']),int(r['e']),int(r['scale']),list(map(int,r['a'])),r['children'])
    assert min(costs)>=rate and F(rate,M)>=F(2,H-1)
    bound=1-F(D,6*math.prod(xs))-F(1,2**100)
    charge=F(1,max(2097153,min(H,6*z-1)))+F(8,3*(2**e-2))+F(sum(costs),M)
    assert 2<=H and 2<=e and charge<bound
    assert all(any(1<d<q and q%d==0 for d in ds) for q in required[key])
    obligations+=len(required[key]);priced+=1;edgecount+=len(children)
roots=[i for i,n in enumerate(indegree) if n==0]
assert all(n in (0,1) for n in indegree) and roots==[0,1,2,2925]
for tag,item in {"0":0,"1":1,"3":2,"19":2925}.items():
    r=next(x for x in json.loads((root/'positive.json').read_text())['rows'] if str(x['id'])==tag)
    assert allstates[item]=='/'.join(map(str,[r['l'],r['b'],r['D'],*r['X']]))
assert len(set(allstates))==2926 and priced==2214 and terminals==712 and edgecount==2922
result=dict(states=len(codes),priced=priced,terminal=terminals,strict_budget_checks=priced,ordered_child_edges=edgecount,roots=roots,local_divisor_demands=obligations,distinct_composite_demands=len({q for qs in required.values() for q in qs}),divisor_vocabulary=len(divisors),numerical_reference=expected,bytes=len(src),sha256=hashlib.sha256(src).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest())
print(json.dumps(result,indent=2))
