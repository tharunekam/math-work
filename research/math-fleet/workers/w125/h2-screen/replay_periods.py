"""Verify a prime certificate and independently enumerate cyclic differences as integers."""
import json,sys,math
from pathlib import Path


def main(path,out):
    data=json.loads(Path(path).read_text());cs=data['prime_certificates'];checked={2}
    for p in sorted(map(int,cs)):
        if p==2:continue
        c=cs[str(p)];fs={int(q):int(e) for q,e in c['minus_one'].items()}
        assert set(fs)<=checked and all(e>0 for e in fs.values()) and math.prod(q**e for q,e in fs.items())==p-1
        for q in fs:
            a=c['witnesses'][str(q)];assert pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1
        checked.add(p)
    rows=[]
    for L,fac in sorted(data['factors'].items(),key=lambda x:int(x[0])):
        k=int(L);q=10**k-1;fac={int(p):e for p,e in fac.items()};assert all(p in checked and e>0 for p,e in fac.items()) and math.prod(p**e for p,e in fac.items())==q
        v=math.prod(p**(e//2) for p,e in fac.items());m=v*v
        if m>10**6:continue
        survivors=[];total=0
        for c in [2,5]:
            residues={c*z*z%m for z in range(m)}
            for r in sorted(residues|{m}):
                total+=1
                B=(q//m)*r;word=str(B).zfill(k);assert len(word)==k
                E=int(''.join(str(abs(int(a)-int(b))) for a,b in zip(word[-1]+word[:-1],word)))
                if m*E%q or (m*E//q)%m not in residues:continue
                if len(set(word))>1:survivors.append(dict(c=c,r=r,E=E))
        rows.append(dict(width=k,v=v,tested=total,nonconstant=survivors))
    Path(out).write_text(json.dumps(rows,indent=2)+'\n');print('widths complete',len(rows),'nonconstant',[(r['width'],len(r['nonconstant'])) for r in rows if r['nonconstant']], 'missing',[k for k in range(1,1+max(r['width'] for r in rows)) if k not in {x['width'] for x in rows}])
if __name__=='__main__':main(*sys.argv[1:])
