"""Check the domain, comparisons and joins in the recorded first order-54 calculation."""
import json
import sys
from fractions import Fraction
from pathlib import Path

folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / 'first-54-data'
def data(name):
    return json.loads((folder/(name+'.json')).read_text())
def unique(rows,key):
    m={r[key]:r for r in rows}
    assert len(m)==len(rows)
    return m
def rounded(v): return int(Fraction(str(v))*10**7)
n=54
C=data('calibration');assert C['orders']==[n,n] and C['normalized'][0][0]==n
goal=int(C['normalized'][0][2]);assert goal==1193098598922
out=[]
coarse=data('coarse');assert len(coarse)==24
for n0,L,slack,where in coarse:
    assert n0==n and slack>0 and len(where)==4
    out.append([L,'cofactor',slack])
local=unique(data('local'),'L')
old=unique(data('original-local'),'L')
joint=unique(data('joint'),'L')
dense=data('dense-62')
assert set(local)==set(range(50,74,2)) and set(joint)==set(range(60,74,2))
for L in range(50,74,2):
    x=local[L];assert x['n']==n and x['spec']==old[L]['spec'] and x['audit']
    assert [v[0] for v in x['audit']]==sorted(set(v[0] for v in x['audit']))
    selected={v[0] for v in x['audit'] if v[5]<=1}
    assert {f['k'] for f in x['failures']}<=selected
    if not x['failures']:
        m=min(r[5] for r in x['audit']);assert m>0
        out.append([L,'local with primitive prices',m]);continue
    j=joint[L];assert int(j['natural'])==goal and j['n']==n and j['start']==min(f['rawMinimum'] for f in x['failures'])
    nxt=max(0,j['start']);opens=[];bounds=[]
    for row in j['cells']:
        a,b,k,*extra=row;assert a==nxt and b>=a;nxt=b
        if k=='empty':continue
        assert k in ('open','proved')
        if k=='open':
            assert row[4]*100000<=goal;opens.append((a,b))
        else:
            assert row[4]*100000>goal;bounds.append(row[4])
    assert nxt==j['max']==606516 and bool(j['accepted'])==(not opens)
    if opens:
        assert L==62 and dense['n']==n and dense['L']==L and dense['spec']==old[L]['spec'] and dense['failures']
        start=min(f['rawMinimum'] for f in dense['failures']);stop=max(b for a,b in opens)
        assert stop<start and [stop,start,len(opens)]==[450000,454321,21]
        out.append([L,'two local partitions with conditional direct',min(bounds),start,stop])
    else:out.append([L,'conditional direct',min(bounds)])
for fn,ran,tag in [('primitive-high',set(range(74,140,2)),'unconditional direct with primitive prices'),('original-high',set(range(140,158,2)),'unconditional direct')]:
    ds=unique(data(fn),'L');assert set(ds)==ran
    for L in sorted(ds):
        d=ds[L];assert d['N']==n and int(d['upper'])==goal and d['joined'] and d['minRaw']==0
        nxt=0;bounds=[]
        for a,b,z,degree,accepted in d['cells']:
            assert a==nxt and b>=a and accepted and z*100000>goal
            nxt=b;bounds.append(z)
        assert nxt==606516;out.append([L,tag,min(bounds)])
ref=data('static-reflected');cap=data('static-capacity');assert ref['orders']==cap['orders']==[54,54]
assert ref['interval']==['.054','.126'] and cap['staticFrom']=='.126' and Fraction(158,n*n)>=Fraction(54,1000)
nxt=54
for r in ref['shelves']:
    assert r['lo']==nxt and rounded(r['adjustedLower'])*100000>goal;nxt=r['cap']
assert nxt==126
assert len(out)==78 and [r[0] for r in out]==list(range(2,158,2))
print(json.dumps({'order':n,'naturalUpper':str(goal),'energies':out,'continuous':ref['interval'],'staticFrom':cap['staticFrom']},indent=2))
