"""Reconstruct projected witness blocks and physical cofactor equations independently of the C++ searches."""
import json
from pathlib import Path
import numpy as np
from lift_quotient23 import equations,refute
from check_medium_quotients import vec,code,sm,total
ROOT=Path(__file__).resolve().parent
def pts(v):return tuple(i for i in range(27) if v>>i&1)
def ray(v):return min(v,code(tuple(-x%3 for x in vec(v))))
def projected(s,blocks):
    C=json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers']
    T=pts(s['T']);holes=sorted(set(range(27))-set(T));w=ray(s['medium']//27);P=s['B_pairs'];lines=s['B_triples']
    A=s['A_triples'];ab=s['AB_pair'];allbs=[*A,*lines,ab,*P,*blocks]
    assert len(T)==23 and len(allbs)==len(set(allbs)) and all(set(pts(b))<=set(T) for b in allbs)
    for i,b in enumerate(allbs):
        for v in allbs[:i]:assert (b&v).bit_count()<=1
    assert all(len(pts(b))==3 and code(total(pts(b)))==0 for b in A)
    assert all(len(pts(b))==3 and ray(code(total(pts(b))))==w for b in lines)
    for b in [ab,*P]:
        x,y=map(vec,pts(b));assert ray(code(tuple((a-c)%3 for a,c in zip(x,y))))==w
    for pencil in [[ab,*A],[ab,*P,*lines]]:
        assert sorted(x for b in pencil for x in pts(b))==list(T)
    rec={'holes':holes,'medium_ray':s['medium'],'medium_triples':A,'medium_pair':ab,
         'three_maximum_matchings':[[*blocks[10*m:10*m+10],P[m]] for m in range(3)]}
    M,_,_=equations(rec)
    # B's remaining single-center hosts have three affine points. Their sum belongs
    # to the physical ray of B, and the quotient fixes the sign unambiguously.
    for b in lines:
        p=pts(b);q=code(total(p));sg=1 if q==s['medium']//27 else -1
        assert ray(q)==w
        for j,c in enumerate(vec(s['medium']%27)):
            r=[0]*70
            for x in p:r[3*T.index(x)+j]=1
            r[-1]=(sg*c)%3;M=np.vstack((M,r))
    assert M.shape==(97,70)
    rank,cert=refute(M)
    return {'medium':s['medium'],'class':s['class'],'rank':rank,'three_maximum_pencils':rec['three_maximum_matchings'],'inconsistency':cert}
def main():
    seeds=json.loads((ROOT/'medium-seeds.json').read_bytes());out=[]
    for ln in (ROOT/'five-seeds.log').read_text().splitlines():
        i,b,cl,n,ok,*raw=ln.split();assert ok=='witness';s=seeds[int(i)];assert (s['medium'],s['class'])==(int(b),int(cl))
        out.append(projected(s,list(map(int,raw))))
    assert len(out)==21 and all(o['inconsistency'] for o in out)
    (ROOT/'five-pencil-witnesses.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('Genuine five-pencil projected layouts:',len(out),'physical augmented inconsistencies:',sum(bool(o['inconsistency']) for o in out),'ranks',sorted(set(o['rank'] for o in out)))
if __name__=='__main__':main()
