"""Independent affine-Fraction replay of reported word and ordinate certificates."""
from fractions import Fraction as F
from itertools import product
from math import comb,isqrt
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
import json

out=Path(__file__).resolve().parent
raw=[json.loads(s) for s in (out.parent/'small.jsonl').read_text().splitlines()]
rows={r['t']:r for r in raw}
def group_add(P,Q,A,B):
    if P is None:return Q
    if Q is None:return P
    u,v=P;x,y=Q
    if u==x:
        if v+y==0:return None
        slope=(3*u**2+2*A*u+B)/(2*v)
    else:slope=(v-y)/(u-x)
    u3=slope**2-A-u-x
    return u3,-v+slope*(u-u3)
def point_word(weights,gens,A,B):
    P=None
    for w,(x,y) in zip(weights,gens,strict=True):
        Q=(x,y if w>=0 else -y)
        for _ in range(abs(w)):P=group_add(P,Q,A,B)
    return P
def basis(r,with666,div):
    c,t=r['c'],r['t'];C=8*c;A=8+9*c;B=C*(c+9)
    G=[(F(C*x),F(C*isqrt((x+1)*(8*x+1)*(c*x+1)))) for x in [0]+r['marks']+([666] if with666 else [])]
    tors=[(F(-8),F(0)),(F(-c),F(0)),(F(-8*c),F(0))]
    supplied=G+tors[:2];H=[]
    def ps(mask):return point_word([(mask>>i)&1 for i in range(len(supplied))],supplied,A,B)
    for mask,x,y in div.get('halves',[]):
        q=(F(x),F(y));assert group_add(q,q,A,B)==ps(mask)
        assert q[1]**2==q[0]**3+A*q[0]**2+B*q[0]+C**2;H.append(q)
    return G+H,tors,A,B,C
def records(name):return [json.loads(z) for z in (out/name).read_text().splitlines()]
def words(d,bound):
    return (sum(2**k*comb(d,k)*comb(bound,k) for k in range(min(d,bound)+1))+1)//2
audit={}
for name,ctrl,fn in [('all-L7.jsonl',False,None),('control-L13.jsonl',True,None),('extended-L6.jsonl',False,'all-division.jsonl'),('extended-control-L9.jsonl',True,'control-division.jsonl')]:
    ext={int(z['t']):z for z in records(fn)} if fn else {}
    stats={'curves':0,'words':0,'finite_coordinate_tests':0,'verified_witnesses':0,'hits_beyond_family':[]}
    for r in records(name):
        t=int(r['t']);row=rows[t];c=row['c'];gens,tors,A,B,C=basis(row,ctrl,ext.get(t,{}))
        assert len(gens)==r['generators'] and words(len(gens),r['bound'])==r['words']
        out_x=set()
        for w in r['hits']:
            P=point_word(w['word'],gens,A,B)
            if w['torsion_index']>=0:P=group_add(P,tors[w['torsion_index']],A,B)
            x,y=int(w['x']),int(w['y']);assert (P[0]/C,abs(P[1]/C))==(x,y)
            assert y>0 and y*y==(x+1)*(8*x+1)*(c*x+1);assert x>0 and x not in out_x;out_x.add(x)
        assert set(row['marks']).issubset(out_x)
        stats['curves']+=1;stats['words']+=r['words'];stats['finite_coordinate_tests']+=r['coordinate_tests'];stats['verified_witnesses']+=len(out_x)
        if out_x-set(row['marks']):stats['hits_beyond_family'].append([t,sorted(out_x-set(row['marks']))])
    audit[name]=stats

# Affine independent COMPLETE data at low radius with signed coefficient vectors,
# including every torsion translate, on six representative curves in both orbits.
controls=[]
for i in [0,1,8,64,68,127]:
    row=raw[i];t=row['t'];gs,Ts,A,B,C=basis(row,False,{})
    found=set();empty=0;count=0;bound=3
    for w in product(range(-bound,bound+1),repeat=len(gs)):
        if sum(map(abs,w))>bound or next((k for k in w if k),1)<0:continue
        P=point_word(w,gs,A,B)
        if P is None:empty+=1;continue
        for T in [None]+Ts:
            Q=group_add(P,T,A,B)
            if Q is None:continue
            count+=1;x=Q[0]/C
            if x.denominator==1 and x>0:found.add(int(x))
    inp=f"{t} 5 0 "+' '.join(map(str,row['marks']))+'\n'
    z=json.loads(check_output([out/'group.run',str(bound)],input=inp.encode()))
    assert (found,empty,count)==({int(h['x']) for h in z['hits']},z['infinity_words'],z['coordinate_tests'])
    controls.append(dict(t=str(t),words=words(len(gs),bound),infinity=empty,finite_charts=count,hits=sorted(found)))
audit['affine_differential_controls']=controls
audit['rows_sha256']=sha256((out.parent/'small.jsonl').read_bytes()).hexdigest()
audit['family_source_sha256']=sha256((out.parent/'family.py').read_bytes()).hexdigest()
audit['old_family_source_sha256']=sha256((out/'prior_generate.py').read_bytes()).hexdigest()
audit['source_scope']='original model (1,8,2t^2-1), exact positive abscissae in program-enumerated words and four rational 2-torsion translates'
(out/'audit.json').write_text(json.dumps(audit,indent=2)+'\n')
print(json.dumps({k:v for k,v in audit.items() if '.jsonl' in k},indent=2))
