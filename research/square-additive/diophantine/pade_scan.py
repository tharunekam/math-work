"""Test the rational fifth-column line, including infinity, for each (3,1) Padé condition."""
import argparse,gzip,itertools,json,math,subprocess,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from complete_four_by_four import align
from genus_two_intersections import sqrtq
from marked_census import read_census
from transpose_search import Registry,rational_square

def sources(directory,previous,extra,only):
    gs,_=read_census(directory);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for f in previous:
        for z in json.loads(f.read_bytes()):add(reg,z,{})
    work={};seen=set()
    for g in reg.grids:
        r=sorted(g['known']);c=[F(z*z) for z in g['roots']]
        for h,cc in enumerate(itertools.combinations(c,4)):
            for d,(rr,cs) in enumerate(((r,cc),(cc,r))):
                key=align(rr,cs)
                if only:seen.add(key)
                else:work.setdefault(key,('catalogue',g['id'],h,d))
    for f in extra:
        with gzip.open(f,'rb') as rd:
            for i,line in enumerate(rd):
                r,c=(list(map(F,x)) for x in json.loads(line))
                for d,(rr,cs) in enumerate(((r,c),(c,r))):
                    k=align(rr,cs)
                    if k not in seen:work.setdefault(k,(f.name,i,d))
    return work

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for s in ['census','binary','out']:p.add_argument('--'+s,type=Path,required=True)
    p.add_argument('--previous',nargs='+',type=Path,required=True);p.add_argument('--extra-cores',nargs='*',type=Path,default=[]);p.add_argument('--only-extra',action='store_true')
    p.add_argument('--primes',type=int,default=24);p.add_argument('--first',type=int);o=p.parse_args();start=time.monotonic()
    cases=sources(o.census,o.previous,o.extra_cores,o.only_extra);it=enumerate(cases.items())
    if o.first:it=itertools.islice(it,o.first)
    pdf=Counter();un=[];ih=sha256();rh=sha256();cases_n=0
    with Path(str(o.out)+'.raw.gz').open('wb') as w,gzip.GzipFile(filename='',fileobj=w,mtime=0,mode='wb') as dest:
        while group:=list(itertools.islice(it,128)):
            lines=[];ss={}
            for i,((r,c),orig) in group:
                M=[math.prod(sqrtq(t+x) for x in c) for t in r];lines.append(' '.join(map(str,[i,*r,*c,*M])))
                ss[i]=[(j,k) for j in range(4) for k in range(j,4) if M[j] and M[k]]
            req=('\n'.join(lines)+'\n').encode();ih.update(req);raw=subprocess.check_output([o.binary.resolve(),str(o.primes)],input=req);rh.update(raw);dest.write(raw);found={}
            for line in raw.decode().splitlines():
                _,*v=line.split();i,*ps=map(int,v);assert len(ps)==len(ss[i]);found[i]=ps
            for i,((r,c),orig) in group:
                ps=found[i];pdf.update(ps);cases_n+=1
                for s,p0 in zip(ss[i],ps):
                    if not p0:un.append([i,orig,list(map(str,r)),list(map(str,c)),s])
            if cases_n%8192==0:print(cases_n,'unresolved',len(un),flush=True)
    st=dict(inputs=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in [o.census,*o.previous,*o.extra_cores]],oriented_cores=cases_n,supports=sum(pdf.values()),max_good_primes=o.primes,
            outcomes=pdf,unresolved=un,input_sha256=ih.hexdigest(),raw_sha256=rh.hexdigest(),seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(cases_n,sum(pdf.values()),'obstructed',sum(pdf.values())-len(un),'unresolved',len(un),flush=True)
if __name__=='__main__':main()
