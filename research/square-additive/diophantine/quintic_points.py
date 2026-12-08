"""Search for new rational points on the five-factor curves in all marked-row square coordinates."""
import argparse,itertools,json,math,subprocess,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_report import certificate
from genus_two_intersections import sqrtq
from half_classes import registry
from transpose_search import rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['base','extra','out','binary']:p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int);p.add_argument('--height',type=int,required=True);p.add_argument('--q',type=int,required=True);p.add_argument('--primes',type=int,default=25);o=p.parse_args();start=time.monotonic()
    B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);previous=defaultdict(set)
    for i,qs,_ in json.loads(o.extra.read_bytes())['cases']:previous[i].update(map(F,qs))
    stats=Counter();rr=[];fives=[];ih=sha256();oh=sha256();rows=[];upto=None if o.count is None else o.start+o.count
    for ix,g in enumerate(G[o.start:upto]):
        i=g['id'];ts=sorted(g['known']);c=[F(x*x) for x in g['roots']];points=set();gs=[];buf=[];seen=set();nnew=0
        for z in ts:
            base=[sqrtq(z+b) for b in c]
            for v in base:
                if not v:continue
                a=[x/v for x in base];d=math.lcm(*(x.denominator for x in a));aa=[int(w*d) for w in a];key=(z,v*v)
                if key in seen:continue
                seen.add(key);buf.append(' '.join(map(str,[len(gs),d,*aa])));gs.append(key)
        wire=('\n'.join(buf)+'\n').encode();ih.update(wire);raw=subprocess.check_output([o.binary.resolve(),str(o.height),str(o.q),str(o.primes)],input=wire);oh.update(raw)
        n=0;checks=0
        for ln in raw.decode().splitlines():
            tag,si,a,b=ln.split();j=int(si)
            if tag=='summary':n+=1;checks+=int(a);continue
            assert tag=='hit';z,sc=gs[j];h=int(a);q=int(b);t=z+sc*F(h,q*q);prod=math.prod(t+x for x in c)
            assert rational_square(prod) and abs(h)<=o.height and 1<=q<=o.q and math.gcd(h,q)==1
            if t in points:continue
            points.add(t);score=sum(rational_square(t+x) for x in c)
            if t in ts or -t in c or t in previous[i]:continue
            nnew+=1;rr.append([i,str(t),score,str(z),str(sc),h,q])
            if score==5:
                cert=[i,str(t),certificate([*ts,t],c)];fives.append(cert);print('FIVE',cert,flush=True);Path(str(o.out)+'.fifth.json').write_text(json.dumps(fives)+'\n')
        assert n==len(gs);stats.update(charts=1,gauges=n,exact_square_tests=checks,rational_points=len(points),marked_controls=len(points&set(ts)),known_auxiliary=len(points&previous[i]),new_auxiliary=nnew)
        rows.append([i,n,checks,len(points),nnew])
        if (ix+1)%100==0:print(ix+1,dict(stats),flush=True)
    rawcases=sum(2*sum(math.gcd(h,q)==1 for h in range(1,o.height+1)) for q in range(1,o.q+1))*stats['gauges']
    res=dict(base_sha256=sha256(o.base.read_bytes()).hexdigest(),extra_sha256=sha256(o.extra.read_bytes()).hexdigest(),start=o.start,count=o.count,height=o.height,denominator_bound=o.q,primes=o.primes,gauge_reduced_parameter_pairs=rawcases,stats=stats,input_sha256=ih.hexdigest(),native_sha256=oh.hexdigest(),per_chart_sha256=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),extra_points=rr,witnesses=fives,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(res,separators=(',',':'))+'\n');print(dict(stats),len(fives),flush=True)
if __name__=='__main__':main()
