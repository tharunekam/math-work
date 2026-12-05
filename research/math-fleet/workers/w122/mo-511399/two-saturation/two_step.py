"""Make one provable index-two enlargement per source, leaving unknown cases explicit."""
from fractions import Fraction as Q
from pathlib import Path
from sympy import primerange
import json,sys
from third_membership import generated_mod,coordinates
from two_membership import decide

def height(P):return max(abs(P[0].numerator),P[0].denominator).bit_length()

def run(source,ledger,stem,pmax):
    groups={}
    for l in open(source):
        v=l.split();groups[tuple(map(int,v[:3]))]=[(Q(x),Q(y)) for x,y in zip(v[4::2],v[5::2])]
    results=[];nextrows=[];blocked=[];closed=0
    for abc0,ts,reps,entries,unres in map(json.loads,open(ledger)):
        abc=tuple(abc0)
        if abc not in groups:continue
        basis=groups[abc]
        if unres==0:closed+=1;continue
        todo=[r for r in entries if r[3] is None];assert len(todo)==unres
        tors=[tuple(map(Q,T)) for T in ts if T]
        choices=[]
        for p in primerange(3,pmax+1):
            H=generated_mod(int(p),abc,basis+tors)
            if H is None:continue
            for code,t,h,missing,k in todo:
                point=tuple(map(Q,h));im=coordinates(int(p),point)
                if im in H:continue
                for i in range(len(basis)):
                    if not code>>i&1:continue
                    new=basis.copy();new[i]=point
                    key=(sum(map(height,new)),max(map(height,new)),i)
                    choices.append((key,new,dict(abc=abc,mask=code,torsion=ts[t],half=h,
                        replaced_index=i,prime=int(p),image_size=len(H),image=im)))
            if choices:break
        if not choices and len(sys.argv)>5:
            tor=[tuple(map(Q,T)) if T else None for T in ts]
            for code,t,h,missing,k in todo:
                point=tuple(map(Q,h));desc=decide(abc,basis,tor,reps,point)
                if desc['status']!='outside':continue
                for i in range(len(basis)):
                    if code>>i&1:
                        new=basis.copy();new[i]=point;key=(sum(map(height,new)),max(map(height,new)),i)
                        choices.append((key,new,dict(abc=abc,mask=code,torsion=ts[t],half=h,
                            replaced_index=i,descent_depth=desc['depth'])))
        if not choices:
            blocked.append(abc);continue
        _,new,step=min(choices,key=lambda x:x[0]);results.append(step)
        nextrows.append((abc,new))
    with open(stem+'-next.txt','w') as f:
        for abc,basis in nextrows:print(*abc,len(basis),*(q for P in basis for q in P),file=f)
    with open(stem+'-blocked.txt','w') as f:
        for abc in blocked:print(*abc,len(groups[abc]),*(q for P in groups[abc] for q in P),file=f)
    Path(stem+'-steps.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in results))
    print(stem,'closed',closed,'genuine extensions',len(results),'blocked',len(blocked),flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]))
