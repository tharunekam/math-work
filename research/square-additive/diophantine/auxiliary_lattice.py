"""Search independently verified new point directions, singly and in mixed combinations."""
import argparse,itertools,json,subprocess,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from genus_two_intersections import sqrtq
from half_classes import registry
from half_group_search import ONE,group_add,point,candidate_points
from pade_exact import ev,monic
from rank_five import multiple
from transpose_search import rational_square

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['base','directions','binary','out']:ap.add_argument('--'+k,type=Path,required=True)
    ap.add_argument('--radii',nargs=3,type=int,default=[32,12,6]);ap.add_argument('--primes',type=int,default=17);o=ap.parse_args();start=time.monotonic();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);src=json.loads(o.directions.read_bytes());ih=sha256();rh=sha256();rows=[];counts=Counter();fives=[]
    for i,picks in src['direction_records']:
        g=G[i];c=[F(z*z) for z in g['roots']];ts=sorted(g['known'],key=lambda t:(-t not in c,t));f=monic([-v for v in c]);branch=-ts[0] in c
        for m,R in enumerate(o.radii,1):
            for sel in itertools.combinations(picks,m):
                if all(old for j,t,old in sel):continue
                extras=[F(t) for j,t,old in sel];gens=[(t,sqrtq(ev(f,t))) for t in ts+extras];D=len(gens)
                wire=(' '.join(map(str,[len(rows),D,*c,*[x for a in gens for x in a]]))+'\n').encode();ih.update(wire)
                raw=subprocess.check_output([o.binary.resolve(),str(R),str(o.primes)],input=wire);rh.update(raw)
                info=[];actual=[]
                for line in raw.decode().splitlines():
                    kind,jj,*zz=line.split();assert int(jj)==len(rows);v=list(map(int,zz))
                    if kind=='prime':info.append(v);continue
                    if kind=='summary':num,n=v;continue
                    assert kind=='candidate';J=ONE
                    for j,((t,y),k) in enumerate(zip(gens,v,strict=True)):J=group_add(f,J,multiple(f,point(t,y),k*(2 if j>=4 else 1)))
                    rr=candidate_points(f,J);good=[x for x in rr if all(rational_square(x+z) for z in c)]
                    actual.append([v,list(map(str,rr)),list(map(str,good))])
                    for x in good:
                        if x not in ts:
                            result=[i,str(x),v,certificate([*ts,x],c)];fives.append(result);print('FIVE',result,flush=True);Path(str(o.out)+'.fifth.json').write_text(json.dumps(fives)+'\n')
                assert n==len(actual) and len(info)==o.primes and num==(2 if branch else 2*R+1)*(2*R+1)**3*(2*R)**(m-1)*R
                rows.append([i,list(map(str,extras)),R,num,info,actual]);counts.update(jobs=1,tested=num,survivors=n)
                if len(rows)%20==0:print(dict(counts),flush=True)
    res=dict(input_sha256=ih.hexdigest(),native_sha256=rh.hexdigest(),directions_sha256=sha256(o.directions.read_bytes()).hexdigest(),radii=o.radii,primes=o.primes,stats=counts,records=rows,witnesses=fives,seconds=time.monotonic()-start)
    o.out.write_text(json.dumps(res,separators=(',',':'))+'\n');print(dict(counts),'five',len(fives),flush=True)
if __name__=='__main__':main()
