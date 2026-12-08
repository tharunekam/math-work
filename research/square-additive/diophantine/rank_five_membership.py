"""Recover the remaining nonbranch point identities in the four known rank-five subgroups."""
import argparse,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import sqrtq
from half_classes import half,registry
from half_group_search import ONE,group_add,neg,point
from pade_exact import divide,ev,monic
from rank_five import multiple

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ['base','extra','membership','rank','binary','out']:cli.add_argument('--'+k,type=Path,required=True)
    o=cli.parse_args();B=json.loads(o.base.read_bytes());E=json.loads(o.extra.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);T=B['torsion_subsets'];rank={r['chart']:F(r['extra']) for r in json.loads(o.rank.read_bytes())['rows']};un=json.loads(o.membership.read_bytes())['unrecovered'];un={(i,F(s)) for i,s,p in un};certs=[];rawh=sha256();radius=2;tested=0
    for i,orig,kernel in E['cases']:
        if i not in rank:continue
        q0=rank[i];qs=list(map(F,orig));k0=qs.index(q0);g=G[i];ts=sorted(g['known']);c=[F(x*x) for x in g['roots']];f=monic([-x for x in c]);P=[point(t,sqrtq(ev(f,t))) for t in ts];W=[point(-x,0) for x in c];H=[]
        for t in ts:
            u,e,_=half(t,c);H.append((u,divide(e,u)[1]))
        Q=[point(t,sqrtq(ev(f,t))) for t in qs]
        certs.append([i,str(q0),[0]*4,1,[]]);pending={j for j,q in enumerate(qs) if (i,q) in un and j!=k0}
        for odd in [1,3,5,7]:
            if not pending:break
            Z=Q[:];Z[k0]=multiple(f,Q[k0],odd);gg=H+Z+P+W;masks=[]
            for a,b,h in kernel:
                if (b>>k0)&1 and b.bit_count()==2:
                    j=(b^(1<<k0)).bit_length()-1
                    if j in pending:masks.append((a,b,h,j))
            wire=[i,len(gg),len(masks),*c]
            for u,v in gg:wire.extend([len(u),len(v),*u,*v])
            for a,b,j,gid in masks:wire.extend([a+(b<<4),sum(1<<h for h in T[j])])
            raw=subprocess.check_output([o.binary.resolve(),'8',str(radius),'1'],input=(' '.join(map(str,wire))+'\n').encode());rawh.update(raw);L=raw.decode().splitlines();tested+=int(L[0].split()[2])
            for ln in L[1:]:
                _,_,h,sg,shift=ln.split();a,b,tor,j=masks[int(h)];sg=int(sg);shift=int(shift)
                if j not in pending:continue
                s=1-2*((sg>>(4+j))&1);s0=1-2*((sg>>(4+k0))&1);qcoeff=-s*s0*odd;ex=[]
                for l in range(4):
                    shift,r=divmod(shift,2*radius+1);e=2*(r-radius)-((1-2*((sg>>l)&1)) if a>>l&1 else 0);ex.append(e*s)
                D=multiple(f,Q[k0],qcoeff)
                for e,gen in zip(ex,H):D=group_add(f,D,multiple(f,gen,e))
                for z in T[tor]:D=group_add(f,D,W[z])
                if D==Q[j]:certs.append([i,str(qs[j]),ex,qcoeff,T[tor]]);pending.remove(j)
        assert not pending,(i,pending)
    assert {(i,F(t)) for i,t,ex,z,T in certs}==un
    res=dict(all_remaining_points=len(certs),certificates=certs,rank_input_sha256=sha256(o.rank.read_bytes()).hexdigest(),native_sha256=rawh.hexdigest(),tested=tested);o.out.write_text(json.dumps(res,indent=2)+'\n');print(len(certs),tested,flush=True)
if __name__=='__main__':main()
