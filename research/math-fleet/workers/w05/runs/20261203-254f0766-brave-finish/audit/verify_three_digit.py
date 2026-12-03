"""Check each produced first-gap witness by reconstructing its actual payments."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys
import three_digit_catalog as gen
here=Path(__file__).resolve().parent
basis=here.parent/'resume-basis'
if not basis.is_dir():
    basis=here.parent/'coin/resume-basis'
sys.path.insert(0,str(basis))
from verify_height3 import check_dual

# Independently check the integer dual bounds, coverage search receipt,
# and four-term polynomial sum used for the universal start budget.
finite=json.loads((here/'span-seven-replay.json').read_bytes())
assert finite['cppSHA256']==hashlib.sha256((basis/'height3_positions.cpp').read_bytes()).hexdigest()
rows=finite['rows']
assert [r['s'] for r in rows]==list(range(7,17))
duals=json.loads((here/'span-seventeen-eighteen-duals.json').read_bytes())+json.loads((basis/'height3_dual_rows.json').read_bytes())[:3]
stage={r['s']:Fraction(r['width']+2,2**r['s']) for r in rows}
stage.update({r[0]:check_dual(r) for r in duals})
assert set(stage)==set(range(7,22))
tail22=Fraction(93203,1048576)
def budget(s):
    assert 7<=s<=22
    return sum((v for i,v in stage.items() if i>=s),tail22)
assert budget(7)==Fraction(1638829,2097152)
def binary(x):
    return tuple(1<<i for i in range(x.bit_length()) if x & (1<<i))
def pay_binary(x,b):
    return [b]*(x//b)+list(binary(x%b))
def verify(s,u,word):
    B=1<<s;A=B+u
    def ray(n,q,h):
        if h<=2:return
        assert h==3 and 8*q<=B and n>=B
        dim=s-(q.bit_length()-1)
        assert q>=1 and q&(q-1)==0 and 7<=dim<=22
        assert Fraction(2*A-n,B)>budget(dim)
    def check(spec,z):
        which,m,n=spec
        mask=binary(m)
        assert max(mask,default=0)<B and B<=n<2*A
        if which=='B+B':
            assert z==False
            candidate=[B,B]+list(mask)
            assert 2<=len(candidate)<=4
            assert len(mask)==0 or max(mask)*4<=B
            alt=[A]+pay_binary(n-A,B)
            assert sum(alt)==sum(candidate)==n and sorted(alt)!=sorted(candidate) and len(alt)<=len(candidate)
            if len(mask)==2:ray(n,min(mask),3)
            return
        assert which in ('A','B','Z')
        C={'A':A,'B':B,'Z':2*B}[which]
        assert which!='Z' or z==True
        cand=[C]+list(mask)
        assert sum(cand)==n
        possibilities=[pay_binary(n,B)]
        if n>=A:possibilities.append([A]+pay_binary(n-A,B))
        if z==True and n>=2*B:possibilities.append([2*B]+pay_binary(n-2*B,B))
        assert any(sum(a)==n and len(a)<=len(cand) and sorted(a)!=sorted(cand) for a in possibilities)
        ray(n,min(mask,default=1),len(mask))
    typ=word[0]
    if typ=='forward':
        assert word[1]==A; ray(A,1,len(binary(u)))
    elif typ=='complement':
        p=2**u.bit_length()
        assert word[1]==B+p;ray(B+p,1,len(binary(p-u)))
    elif typ=='unconditional':check(word[1],None)
    elif typ=='split2B':
        check(word[1],True);check(word[2],False)
    else:raise AssertionError(typ)
if __name__=='__main__':
    out=[]
    for s in map(int,sys.argv[1:]):
        row=gen.run(s,True);ws=row.pop('witnesses')
        for u,w in ws.items():verify(s,u,w)
        assert sorted([*ws,*row['survivors']])==list(range(1,2**s,2))
        row['witnessSHA256']=hashlib.sha256(json.dumps(ws,sort_keys=True,separators=(',',':')).encode()).hexdigest()
        out.append(row)
        print(s,len(ws),len(row['survivors']),flush=True)
    rec={'status':'independent witness reconstruction for a finite auxiliary classification','corridorChargeAtSeven':str(budget(7)),'generatorSHA256':hashlib.sha256((here/'three_digit_catalog.py').read_bytes()).hexdigest(),'finiteReplayVerified':True,'records':out,'leanChecked':False,'rootSolved':False}
    (here/'three-digit-check.json').write_text(json.dumps(rec,indent=2)+'\n')
