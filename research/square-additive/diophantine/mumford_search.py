"""Reduce interpolation divisors on five-factor curves and check every surviving rational root."""
import argparse,itertools,json,math,subprocess,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from genus_two_intersections import datum,multiply,sqrtq
from marked_census import read_census
from transpose_search import Registry,rational_square

def trim(a):
    while a and not a[-1]:a.pop()
    return a

def divide(a,b):
    assert b and b[-1]==1
    a=list(a);q=[F(0)]*max(0,len(a)-len(b)+1)
    for i in range(len(q)-1,-1,-1):
        u=a[i+len(b)-1];q[i]=u
        for k,v in enumerate(b):a[i+k]-=u*v
    return trim(q),trim(a)

def reduced(f,x,jet,ids,sg):
    u=[F(1)];v=[F(0)]*len(ids);dd=[]
    for i,h in enumerate(ids):
        s=-1 if (sg>>h)&1 else 1;row=[s*jet[h][0]]
        for k in range(1,i+1):
            old=ids[i-k];row.append(s*jet[h][k] if old==h else (row[-1]-dd[-1][k-1])/(x[h]-x[old]))
        dd.append(row)
        for k,z in enumerate(u):v[k]+=row[-1]*z
        u=multiply(u,[-x[h],F(1)])
    v=trim(v)
    while len(u)>3:
        t=multiply(v,v) if v else []
        s=trim([(f[i] if i<len(f) else 0)-(t[i] if i<len(t) else 0) for i in range(max(len(f),len(t)))])
        q,rem=divide(s,u);assert not rem and q
        u=[a/q[-1] for a in q];_,vv=divide(v,u);v=[-y for y in vv]
    if len(u)==1:return u,v,[]
    if len(u)==2:return u,v,[-u[0]]
    disc=u[1]**2-4*u[0]
    return u,v,sorted({(-u[1]+s*sqrtq(disc))/2 for s in (-1,1)}) if rational_square(disc) else []

def extend_jets(f,x,y,jet,n):
    for t,yy,h in zip(x,y,jet):
        if not yy:continue
        while len(h)<n:
            k=len(h);a=sum(math.comb(i,k)*u*t**(i-k) for i,u in enumerate(f) if i>=k)
            h.append((a-sum(h[j]*h[k-j] for j in range(1,k)))/(2*yy))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['census','out','binary']:ap.add_argument('--'+k,type=Path,required=True)
    ap.add_argument('--previous',type=Path,nargs='+',required=True);ap.add_argument('--extra',type=Path);ap.add_argument('--full-only',action='store_true')
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--stop',type=int);ap.add_argument('--length',nargs=2,type=int,default=[5,6]);ap.add_argument('--primes',type=int,default=15);ap.add_argument('--maximum-points',type=int,default=14)
    o=ap.parse_args();start=time.monotonic();gs,_=read_census(o.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for q in o.previous:
        for row in json.loads(q.read_bytes()):add(reg,row,{})
    ext=defaultdict(set);logs=[];nov=[];extra_cert={};ww=[];counts=Counter();ih=sha256();oh=sha256()
    if o.extra:
        for i,t,score in json.loads(o.extra.read_bytes())['extra_points']:ext[i].add(F(t))
    eligible=[g for g in reg.grids[o.start:o.stop] if not o.extra or ext[g['id']]]
    for pos in range(0,len(eligible),12):
        batch=eligible[pos:pos+12];jobs={};lines=[]
        for g in batch:
            i=g['id'];points=sorted(ext[i],key=lambda t:(t.numerator.bit_length()+t.denominator.bit_length(),t))
            base=len({-F(w*w) for w in g['roots']}|g['known']);z=datum(g,points[:max(0,o.maximum_points-base)]);cols,f,x,y,jet=z
            extend_jets(f,x,y,jet,o.length[1]);jobs[i]=z
            lines.append(' '.join(map(str,[i,len(x),*f,*[w for pair in zip(x,y) for w in pair]])))
        wire=('\n'.join(lines)+'\n').encode();ih.update(wire)
        raw=subprocess.check_output([o.binary.resolve(),*map(str,o.length),str(o.primes),str(int(o.full_only))],input=wire);oh.update(raw);hits=defaultdict(list);summ={}
        for line in raw.decode().splitlines():
            k,*fields=line.split();i,*v=map(int,fields)
            if k=='hit':m,*ids,sg=v;assert m==len(ids);hits[i].append((ids,sg));continue
            assert k=='curve' and v[1]==len(hits[i]);summ[i]=v[0]
        assert set(summ)==set(jobs)
        for i,(cols,f,x,y,jet) in jobs.items():
            known=reg.grids[i]['known'];seen=set();nnew=0;qual=Counter()
            for ids,sg in hits[i]:
                u,v,roots=reduced(f,x,jet,ids,sg)
                for t in roots:
                    val=sum(a*t**k for k,a in enumerate(v));assert val**2==math.prod(t+c for c in cols)
                    if t in seen:continue
                    seen.add(t);score=sum(rational_square(t+c) for c in cols)
                    if t not in x:
                        nnew+=1;nov.append([i,str(t),score]);extra_cert[i,str(t)]=[ids,sg,list(map(str,u)),list(map(str,v))];qual[score]+=1
                    if score==5 and t not in known:
                        w=certificate([*known,t],cols);ww.append(dict(chart=i,offset=str(t),certificate=w));print('FIVE',i,t,flush=True)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
            row=[i,summ[i],len(hits[i]),len(seen),nnew];logs.append(row)
            counts.update(dict(zip(['divisors','finite_survivors','distinct_rational_roots','additional_points'],row[1:])))
        if (pos+12)%360==0:print('charts',pos+12,'new',len(nov),flush=True)
    sr=[o.census,*o.previous]+([o.extra] if o.extra else [])
    result=dict(sources=[[q.name,sha256(q.read_bytes()).hexdigest()] for q in sr],charts=len(logs),start=o.start,stop=o.stop,full_only=o.full_only,length=o.length,
                primes=o.primes,maximum_points=o.maximum_points,counts=counts,input_sha256=ih.hexdigest(),native_sha256=oh.hexdigest(),per_chart_sha256=sha256(json.dumps(logs,separators=(',',':')).encode()).hexdigest(),
                extra_points=nov,certificates=[[i,t,*c] for (i,t),c in extra_cert.items()],witnesses=ww,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print(dict(counts),'five',len(ww),flush=True)
if __name__=='__main__':main()
