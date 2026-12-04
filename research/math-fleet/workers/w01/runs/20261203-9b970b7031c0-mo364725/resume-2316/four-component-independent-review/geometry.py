"""Compute unit-obstructing physical arrows and the four ordinary faces without using the author's finite table."""
import json,sys
from collections import Counter
from itertools import combinations,product
from pathlib import Path
sys.dont_write_bytecode=True
from prerequisites import determinant
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'three-component-review'))
from incidence import FACES

B=((0,0,1,2,1),(0,0,1,-2,0),(1,0,0,2,1),(1,0,0,-2,0),(0,0,2,1,0),(0,0,2,-1,0),(0,1,2,0,0),(0,1,-2,0,0),(1,0,0,0,-1),(0,1,0,0,0),(0,0,0,0,1),(0,0,2,0,0))

def source_cut():
    cof=[(ids,[(-1)**i*determinant([B[k][:i]+B[k][i+1:] for k in ids]) for i in range(5)]) for ids in combinations(range(len(B)),4)]
    examples={}
    for gain in (-2,0,2):
        v=(1,gain,0,0,0)
        witnesses=[ids for ids,row in cof if abs(sum(x*y for x,y in zip(v,row)))==1]
        assert witnesses
        examples[str(gain)]={'unit_minors':len(witnesses),'example_indices_zero_based':list(witnesses[0])}
    return examples

def cycle():
    # A nonzero even old sum supported only in j forces a two-occurrence face.
    # Zero old sum with nonzero side sum has the same parity and lies in j as well.
    refs=((0,1),(2,0),(2,2))
    target=(2,1,-1);count=Counter()
    for values in product(range(-2,3),repeat=6):
        face_types=[];ordinary=[]
        for bs,face in FACES:
            occ=[(i,sg*(1 if values[i]>0 else -1),abs(values[i])==2) for i,sg in face if values[i]]
            if len(occ)!=2:break
            old=sum(q for _,q,_ in occ);delta=sum(q for _,q,b in occ if b)
            orient=1 if (old,delta)>(0,0) else -1
            v=(orient*old,orient*delta)
            if v not in refs:break
            (i,_,side),(j,_,t)=occ
            ordinary.append((min(i,j),max(i,j),side!=t,old!=0))
            face_types.append((refs.index(v),bs*orient))
        if len(face_types)!=4:continue
        r=tuple(sum(c for j,c in face_types if j==i) for i in range(3))
        if r not in (target,tuple(-v for v in target)):continue
        count['oriented_realizations']+=1
        links={(i,j) for i,j,cross,bad in ordinary}
        assert len(links)==4
        assert sorted(Counter(j for edge in links for j in edge).values())==[2,2,2,2]
        assert Counter((cross,bad) for _,_,cross,bad in ordinary)=={(True,False):2,(False,True):2}
    assert count['oriented_realizations']>0
    return dict(count)
if __name__=='__main__':print(json.dumps(dict(source_cut=source_cut(),forbidden_cycle=cycle()),indent=2))
