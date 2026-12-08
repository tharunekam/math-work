"""Search all marked-point coefficient vectors in an outer L-infinity box on selected charts."""
import argparse,gzip,json,math,subprocess,time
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

def count_domains(R,L,branch):
    # Full signed vectors of norm <= L with bounded coordinates, folded under negation.
    poly=[1]
    for j in range(4):
        choices=[1,1] if branch and j==0 else [1]+[2]*R
        poly=[sum(poly[h-k]*choices[k] for k in range(len(choices)) if 0<=h-k<len(poly)) for h in range(min(L,len(poly)+len(choices)-2)+1)]
    raw=(2 if branch else 2*R+1)*(2*R+1)**3
    return (raw-sum(poly))//2

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['base','extra','binary','out']:p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--selection',choices=['enriched','remainder','all'],required=True);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int);p.add_argument('--radius',type=int,default=32);p.add_argument('--skip-l1',type=int,default=8);p.add_argument('--primes',type=int,default=13);o=p.parse_args();start=time.monotonic()
    B=json.loads(o.base.read_bytes());E=json.loads(o.extra.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);sel={i for i,qs,k in E['cases']}
    charts=[g for g in G if o.selection=='all' or (g['id'] in sel)==(o.selection=='enriched')][o.start:None if o.count is None else o.start+o.count];ih=sha256();rh=sha256();rows=[];stats=Counter();wins=[]
    linefile=Path(str(o.out)+'.checkpoints.jsonl')
    for j,g in enumerate(charts):
        i=g['id'];c=[F(x*x) for x in g['roots']];ts=sorted(g['known'],key=lambda a:(-a not in c,a));f=monic([-a for a in c]);gg=[(t,sqrtq(ev(f,t))) for t in ts];wire=(' '.join(map(str,[i,*c,*[a for x in gg for a in x]]))+'\n').encode();ih.update(wire);pcount=o.primes
        while True:
            raw=subprocess.check_output([o.binary.resolve(),str(o.radius),str(pcount),str(o.skip_l1)],input=wire);L=raw.decode().splitlines();tot,n=map(int,L[-1].split()[2:])
            if n==0 or pcount>=23 or o.radius<=8:break
            pcount+=5
        rh.update(raw);primes=[];actual=[];gens=[point(x,y) for x,y in gg];storage={}
        for z in L[:-1]:
            tag,ii,*v=z.split();assert int(ii)==i
            if tag=='prime':primes.append(list(map(int,v)));continue
            assert tag=='candidate';ex=list(map(int,v));D=ONE
            for k,q in enumerate(ex):
                if (k,q) not in storage:storage[k,q]=multiple(f,gens[k],q)
                D=group_add(f,D,storage[k,q])
            rr=candidate_points(f,D);ok=[t for t in rr if all(rational_square(t+a) for a in c)]
            actual.append([ex,list(map(str,rr)),list(map(str,ok))])
            for t in ok:
                if t not in ts:
                    w=[i,str(t),ex,certificate([*ts,t],c)];wins.append(w);print('FIVE',w,flush=True);Path(str(o.out)+'.fifth.json').write_text(json.dumps(wins)+'\n')
        assert len(actual)==n and len(primes)==pcount and tot==count_domains(o.radius,o.skip_l1,-ts[0] in c)
        row=[i,list(map(str,ts)),tot,primes,actual];rows.append(row);stats.update(charts=1,tested=tot,finite_survivors=n)
        with linefile.open('w' if j==0 else 'a') as fp:fp.write(json.dumps(row,separators=(',',':'))+'\n')
        if (j+1)%25==0:print(j+1,'of',len(charts),dict(stats),flush=True)
    result=dict(base_sha256=sha256(o.base.read_bytes()).hexdigest(),extra_sha256=sha256(o.extra.read_bytes()).hexdigest(),selection=o.selection,start=o.start,count=o.count,radius=o.radius,skip_l1=o.skip_l1,prime_budget=o.primes,stats=stats,rows=rows,input_sha256=ih.hexdigest(),native_sha256=rh.hexdigest(),witnesses=wins,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print(dict(stats),'five',len(wins),flush=True)
if __name__=='__main__':main()
