"""Search the class-trivial rank-five lattice on the four curves with independent auxiliary points."""
import argparse,json,subprocess,time
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from genus_two_intersections import sqrtq
from half_classes import registry
from half_group_search import ONE,group_add,neg,point,candidate_points
from pade_exact import ev,monic
from transpose_search import rational_square

def multiple(f,p,k):
    if k<0:return multiple(f,neg(p),-k)
    acc=ONE
    while k:
        if k%2:acc=group_add(f,acc,p)
        k//=2
        if k:p=group_add(f,p,p)
    return acc
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ['base','extra','binary','out']:cli.add_argument('--'+k,type=Path,required=True)
    cli.add_argument('--radius',type=int,default=32);cli.add_argument('--inner',type=int,default=0);cli.add_argument('--primes',type=int,default=16);o=cli.parse_args();start=time.monotonic();B=json.loads(o.base.read_bytes());E=json.loads(o.extra.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']])
    idx={i for i,a,b in E['improved']};rows=[];ih=sha256();oh=sha256();total=0;survivors=0;fives=[]
    for i,extras,kernel in E['cases']:
        if i not in idx:continue
        qs=list(map(F,extras))
        # An individual extra adds a dimension modulo two exactly when its isolated parity
        # occurs in no kernel vector, allowing arbitrary marked/torsion coordinates.
        jj=[j for j in range(len(qs)) if not any(bb==1<<j for a,bb,h in kernel)]
        j=min(jj,key=lambda k:(qs[k].numerator.bit_length()+qs[k].denominator.bit_length(),k));q=qs[j]
        g=G[i];c=[F(x*x) for x in g['roots']];f=monic([-z for z in c]);ts=sorted(g['known']);gg=[(x,sqrtq(ev(f,x))) for x in [*ts,q]]
        wire=(' '.join(map(str,[i,*c,*[a for r in gg for a in r]]))+'\n').encode();ih.update(wire)
        raw=subprocess.check_output([o.binary.resolve(),str(o.radius),str(o.primes),str(o.inner)],input=wire);oh.update(raw)
        pinfo=[];cands=[];gpts=[point(x,y) for x,y in gg];gpts[-1]=group_add(f,gpts[-1],gpts[-1]);cache={}
        for ln in raw.decode().splitlines():
            tag,idx0,*vs=ln.split();assert int(idx0)==i;v=list(map(int,vs))
            if tag=='prime':pinfo.append(v);continue
            if tag=='summary':tot,n=v;assert n==len(cands);continue
            assert tag=='hit';Z=ONE
            for k,a in enumerate(v):
                if (k,a) not in cache:cache[k,a]=multiple(f,gpts[k],a)
                Z=group_add(f,Z,cache[k,a])
            rr=candidate_points(f,Z);full=[t for t in rr if all(rational_square(t+b) for b in c)];cands.append([v,list(map(str,rr)),list(map(str,full))])
            for t in full:
                if t not in ts:
                    cert=[i,str(t),v,certificate([*ts,t],c)];fives.append(cert);print('FIVE',cert,flush=True);Path(str(o.out)+'.fifth.json').write_text(json.dumps(fives)+'\n')
        assert tot==(2*o.radius+1)**4*o.radius-(2*o.inner+1)**4*o.inner and len(pinfo)==o.primes;total+=tot;survivors+=n
        rows.append(dict(chart=i,extra_index=j,extra=str(q),rank_increases_without_other_extras=True,rows=list(map(str,ts)),columns=list(map(str,c)),prime_subgroups=pinfo,tested=tot,exact_candidates=cands));print(i,tot,n,flush=True)
    out=dict(base_sha256=sha256(o.base.read_bytes()).hexdigest(),enriched_sha256=sha256(o.extra.read_bytes()).hexdigest(),tested=total,finite_survivors=survivors,radius=o.radius,inner=o.inner,good_primes=o.primes,rows=rows,input_sha256=ih.hexdigest(),native_sha256=oh.hexdigest(),witnesses=fives,seconds=time.monotonic()-start)
    o.out.write_text(json.dumps(out,indent=2)+'\n');print(total,survivors,'fives',len(fives),flush=True)
if __name__=='__main__':main()
