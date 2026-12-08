"""Resolve direct-search points against the independent auxiliary classes and the marked halves."""
import argparse,itertools,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import sqrtq
from half_classes import half,registry
from half_group_search import ONE,group_add,point
from pade_exact import divide,ev,monic
from rank_five import multiple

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['base','extra','points','directions','binary','out']:ap.add_argument('--'+k,type=Path,required=True)
    o=ap.parse_args();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,s in B['sources']]);E=json.loads(o.extra.read_bytes());T=B['torsion_subsets'];dirs={i:{j for j,t,old in d} for i,d in json.loads(o.directions.read_bytes())['direction_records']};new={(i,F(t)) for i,t,y in json.loads(o.points.read_bytes())['new_ordinates']};certs=[];un=[];total=0;dig=sha256();R=2
    for i,rawQ,kernel in E['cases']:
        Q=list(map(F,rawQ));basis=dirs.get(i,set());pend={j for j,t in enumerate(Q) if (i,t) in new and j not in basis}
        if not pend:continue
        g=G[i];c=[F(z*z) for z in g['roots']];ts=sorted(g['known']);f=monic([-v for v in c]);P=[point(t,sqrtq(ev(f,t))) for t in ts];W=[point(-v,0) for v in c];H=[]
        for t in ts:
            u,v,_=half(t,c);H.append((u,divide(v,u)[1]))
        QQ=[point(t,sqrtq(ev(f,t))) for t in Q];allg=H+QQ+P+W;masks=[]
        for j in pend:
            used=sum(1<<h for h in {*basis,j})
            masks.extend((j,a,b,ti) for a,b,ti in kernel if b>>j&1 and not (b&~used))
        buf=[i,len(allg),len(masks),*c]
        for u,v in allg:buf.extend([len(u),len(v),*u,*v])
        for j,a,b,t in masks:buf.extend([a+(b<<4),sum(1<<n for n in T[t])])
        raw=subprocess.check_output([o.binary.resolve(),'8',str(R),'1'],input=(' '.join(map(str,buf))+'\n').encode());dig.update(raw);lines=raw.decode().splitlines();total+=int(lines[0].split()[2])
        for ln in lines[1:]:
            _,_,h,sg,sh=ln.split();j,a,b,t=masks[int(h)]
            if j not in pend:continue
            sg=int(sg);sh=int(sh);s=1-2*((sg>>(j+4))&1);ex=[]
            for m in range(4):
                sh,l=divmod(sh,2*R+1);e=2*(l-R)-((1-2*((sg>>m)&1)) if a>>m&1 else 0);ex.append(s*e)
            coeff=[(h,-s*(1-2*((sg>>(4+h))&1))) for h in sorted(basis) if b>>h&1]
            Z=ONE
            for h,k in enumerate(ex):Z=group_add(f,Z,multiple(f,H[h],k))
            for h,k in coeff:Z=group_add(f,Z,multiple(f,QQ[h],k))
            for h in T[t]:Z=group_add(f,Z,W[h])
            if Z==QQ[j]:certs.append([i,str(Q[j]),ex,[[str(Q[h]),n] for h,n in coeff],T[t]]);pend.remove(j)
        un.extend([i,str(Q[j])] for j in sorted(pend))
    o.out.write_text(json.dumps(dict(input_sha256=sha256(o.extra.read_bytes()).hexdigest(),tested=total,certificates=certs,unrecovered=un,native_sha256=dig.hexdigest()),indent=2)+'\n');print('additional relations',len(certs),'unrecovered',un,'tested',total)
if __name__=='__main__':main()
