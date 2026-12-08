"""Use square divisors of anchor differences to obtain small integral-gap presentations."""
import argparse,collections,itertools,json,math,subprocess,time
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from sympy import factorint
from asymmetric_direct_verify import verify
from transpose_search import rational_square

@lru_cache(None)
def factors(n):
    fs={int(p):int(e) for p,e in factorint(n).items()}
    assert math.prod(p**e for p,e in fs.items())==n
    return fs

def prepare(seed,hi):
    marks,roots,_=seed;known=[F(m)**2-roots[0]**2 for m in marks];cols=[z*z for z in roots]
    opts=[]
    for i,j in itertools.combinations(range(5),2):
        diff=cols[j]-cols[i];ff=collections.Counter(factors(roots[j]-roots[i]))+collections.Counter(factors(roots[j]+roots[i]))
        big=math.prod(p**(e//2) for p,e in ff.items());D=diff//(big*big);assert D*big*big==diff
        if D*hi**2>=2**64:continue
        lev=[]
        for k in range(5):
            if k in (i,j):continue
            x=F(cols[k]-cols[i],big*big)
            v=math.prod(p**((e+1)//2) for p,e in factors(x.denominator).items())
            top=x*v*v;assert top.denominator==1 and x==F(int(top),v*v)
            lev.append((int(top),v))
        if any(abs(a)>=2**63 or b>=2**31 for a,b in lev):continue
        vals=[(x+cols[i])/(big*big) for x in known];assert all(rational_square(z) for z in vals)
        labs=tuple((F(a,b*b),a,b) for a,b in lev)
        cost=(D,-sum(math.isqrt(v.denominator)<=hi for v in vals),max(abs(a).bit_length()+b.bit_length() for a,b in lev))
        opts.append((cost,D,tuple(sorted(labs)),sorted(vals),dict(indices=[i,j],root_scale=big,anchor=cols[i])))
    return min(opts,key=lambda t:t[0]) if opts else None

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--seeds',nargs='+',type=Path,required=True);ap.add_argument('--binary',type=Path,required=True)
    ap.add_argument('--lo',type=int,default=1);ap.add_argument('--hi',type=int,required=True);ap.add_argument('--out',type=Path,required=True);o=ap.parse_args();since=time.monotonic()
    chart_data={};mapping=[];skip=[]
    for f in o.seeds:
        for ix,seed in enumerate(json.loads(f.read_bytes())):
            opt=prepare(seed,o.hi)
            if opt is None:skip.append([f.name,ix]);continue
            cost,d,labs,known,meta=opt;key=d,labs
            if key in chart_data:assert chart_data[key]==known
            chart_data[key]=known;mapping.append((f.name,ix,key,meta))
    keys=sorted(chart_data);idx={k:i for i,k in enumerate(keys)};charts=[];wire=[]
    for i,(d,labs) in enumerate(keys):
        extra=[v for x,a,b in labs for v in (a,b)];wire.append(' '.join(map(str,[i,d,*extra])))
        charts.append([d,[str(z[0]) for z in labs],list(map(str,chart_data[keys[i]]))])
    ch=Path(str(o.out)+'.charts.json');ch.write_text(json.dumps(charts,separators=(',',':'))+'\n');req=('\n'.join(wire)+'\n').encode()
    print('prepared',len(keys),'cases,',len(skip),'skips,',len(set(k[0] for k in keys)),'integer gaps',flush=True)
    rp=Path(str(o.out)+'.raw')
    with rp.open('wb') as w:subprocess.run([o.binary.resolve(),str(o.lo),str(o.hi)],input=req,stdout=w,check=True)
    verify_report=verify(ch,rp,o.lo,o.hi);verify_report.update(sources=[(f.name,sha256(f.read_bytes()).hexdigest()) for f in o.seeds],input_sha256=sha256(req).hexdigest(),
        mappings=[[f,i,idx[k],mt] for f,i,k,mt in mapping],skipped=skip,seconds=time.monotonic()-since)
    Path(str(o.out)+'.json').write_text(json.dumps(verify_report,separators=(',',':'))+'\n')
    print(verify_report['totals'],'controls',verify_report['verified_known_recoveries'],'five',len(verify_report['witnesses']),flush=True)
if __name__=='__main__':main()
