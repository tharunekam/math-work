"""Intersect the five-factor genus-two curve with signed quadratic and cubic Hermite interpolants."""
import argparse,itertools,json,math,subprocess,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from marked_census import read_census
from transpose_search import Registry,rational_square

def multiply(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def polynomial(cols):
    f=[F(1)]
    for c in cols:f=multiply(f,[c,F(1)])
    return f

def sqrtq(x):return F(math.isqrt(x.numerator),math.isqrt(x.denominator))

def datum(g,extended=()):
    cols=[F(r*r) for r in g['roots']];fs=polynomial(cols);points={-c:F(0) for c in cols}
    for t in [*g['known'],*extended]:
        z=math.prod(t+c for c in cols);assert rational_square(z);points[t]=sqrtq(z)
    xx=sorted(points);yy=[points[t] for t in xx];jets=[]
    for x,y in zip(xx,yy):
        h=[y]
        if y:
            for k in range(1,4):
                df=sum(math.comb(i,k)*a*x**(i-k) for i,a in enumerate(fs) if i>=k)
                h.append((df-sum(h[i]*h[k-i] for i in range(1,k)))/(2*y))
        jets.append(h)
    return cols,fs,xx,yy,jets

def residue(f,x,jet,idx,sg,verify=False):
    p=[F(1)];g=[F(0)]*len(idx);d=[]
    for i,v in enumerate(idx):
        sign=-1 if (sg>>v)&1 else 1;row=[sign*jet[v][0]]
        for k in range(1,i+1):
            old=idx[i-k]
            row.append(sign*jet[v][k] if old==v else (row[-1]-d[-1][k-1])/(x[v]-x[old]))
        for k,y in enumerate(p):g[k]+=row[-1]*y
        d.append(row);p=multiply(p,[-x[v],F(1)])
    g2=multiply(g,g);fg=[(f[i] if i<len(f) else 0)-(g2[i] if i<len(g2) else 0) for i in range(max(len(f),len(g2)))]
    q=[]
    for i in range(len(fg)-1,len(p)-2,-1):
        a=fg[i];q.append(a)
        for k,t in enumerate(p):fg[i-len(p)+1+k]-=a*t
    assert not any(fg);q.reverse();assert len(q)==3
    c,b,a=q
    if not a:return [-c/b] if b else []
    disc=b*b-4*a*c
    if not rational_square(disc):return []
    s=sqrtq(disc);return sorted({(-b+s)/(2*a),(-b-s)/(2*a)})

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['census','out','binary']:p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--previous',type=Path,nargs='+',required=True);p.add_argument('--extended',type=Path);p.add_argument('--primes',type=int,default=19);p.add_argument('--maximum-points',type=int,default=12)
    opt=p.parse_args();start=time.monotonic();gs,_=read_census(opt.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for q in opt.previous:
        for s in json.loads(q.read_bytes()):add(reg,s,{})
    extended=defaultdict(set)
    if opt.extended:
        for i,t,k in json.loads(opt.extended.read_bytes())['extra_points']:extended[i].add(F(t))
    records=[];extra=[];ww=[];counters=Counter();h1=sha256();h2=sha256()
    for pos in range(0,len(reg.grids),30):
        chunk=reg.grids[pos:pos+30];jobs={};lines=[]
        for g in chunk:
            i=g['id'];e=sorted(extended[i],key=lambda t:(t.numerator.bit_length()+t.denominator.bit_length(),t))
            if opt.extended and not e:continue
            base=len({-F(r*r) for r in g['roots']}|g['known']);arr=datum(g,e[:max(0,opt.maximum_points-base)]);jobs[i]=arr
            c,f,x,y,j=arr;lines.append(' '.join(map(str,[i,len(x),*f,*[u for a,b in zip(x,y) for u in (a,b)]])))
        if not lines:continue
        payload=('\n'.join(lines)+'\n').encode();raw=subprocess.check_output([opt.binary.resolve(),str(opt.primes)],input=payload);h1.update(payload);h2.update(raw)
        hits=defaultdict(list);summ={}
        for line in raw.decode().splitlines():
            tag,*vs=line.split();i,*v=map(int,vs)
            if tag=='hit':
                m,*ind,sign=v;assert len(ind)==m;hits[i].append((ind,sign));continue
            assert tag=='curve' and len(hits[i])==v[1];summ[i]=v[0]
        assert set(summ)==set(jobs)
        for i,(cols,fs,xx,yy,jets) in jobs.items():
            checked=set();n=0;new=0
            for indices,sign in hits[i]:
                for t in residue(fs,xx,jets,indices,sign):
                    n+=1
                    if t in checked:continue
                    checked.add(t)
                    prod=math.prod(t+c for c in cols);assert rational_square(prod)
                    if t in xx:continue
                    new+=1;score=sum(rational_square(t+c) for c in cols);extra.append([i,str(t),score])
                    if score==5:
                        w=certificate([*reg.grids[i]['known'],t],cols);ww.append(dict(grid=i,offset=str(t),certificate=w));print('FIVE',i,t,flush=True)
                        Path(str(opt.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
            record=[i,summ[i],len(hits[i]),n,len(checked),new];records.append(record)
            counters.update(dict(zip(['interpolations','native_survivors','rational_roots','distinct_rational_roots','new_nonbranch_points'],record[1:])))
        if (pos+30)%600==0:print('charts',pos+30,'extra',len(extra),flush=True)
    sr=[opt.census,*opt.previous]+([opt.extended] if opt.extended else []);st=dict(sources=[[q.name,sha256(q.read_bytes()).hexdigest()] for q in sr],charts=len(records),primes=opt.primes,maximum_points=opt.maximum_points,counts=counters,
        input_sha256=h1.hexdigest(),raw_sha256=h2.hexdigest(),per_chart_sha256=sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),extra_points=extra,witnesses=ww,seconds=time.monotonic()-start)
    Path(str(opt.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(dict(counters),'five',len(ww),flush=True)
if __name__=='__main__':main()
