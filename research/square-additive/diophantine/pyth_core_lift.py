"""Enlarge both sides of exact 3x3 multiplicative Pythagorean cores and cross-check every bridge."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import gzip,json,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from pyth_multiplier_search import expand
from transpose_search import rational_square

def pyth(z):return rational_square(1+z*z)

def canonical(left,right):
    forms=[]
    for a,b in ((left,right),(right,left)):
        for inv in (False,True):
            x=sorted(1/z if inv else z for z in a);y=sorted(1/z if inv else z for z in b)
            forms.append((tuple(z*y[0] for z in x),tuple(z/y[0] for z in y)))
    return min(forms)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--raw',type=Path,nargs='+',required=True);p.add_argument('--engine',type=Path,required=True)
    p.add_argument('--exclude',type=Path,nargs='*',default=[])
    p.add_argument('--height',type=int,default=3000);p.add_argument('--bits',type=int,default=800);p.add_argument('--basis',type=int,default=12);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();start=time.monotonic();cores=set();excluded=set();sources=[];direct=defaultdict(set)
    for f in [*o.exclude,*o.raw]:
        buf=f.read_bytes();data=gzip.decompress(buf) if f.suffix=='.gz' else buf;raw_count=0;dest=excluded if f in o.exclude else cores
        for line in data.decode().splitlines():
            typ,*rest=line.split()
            if typ=='summary':continue
            assert typ=='core';vals=list(map(F,rest));cols=[F(1),*vals[:2]];scales=vals[2:]
            assert len(scales)>=3 and all(pyth(z*t) for z in cols for t in scales)
            for rows in combinations(scales,3):dest.add(canonical(rows,cols));raw_count+=1
        sources.append(dict(name=f.name,sha256=sha256(buf).hexdigest(),marked_cores=raw_count,excluded=f in o.exclude))
    cores-=excluded
    for L,R in cores:
        for a,b in [(L,R),(R,L)]:
            for x,y in combinations(a,2):direct[y/x].update(x*t for t in b)
    ms=sorted(direct);req=''.join(f'{i} {m.numerator} {m.denominator}\n' for i,m in enumerate(ms))
    print('canonical cores',len(cores),'direct pair ratios',len(ms),flush=True)
    proc=subprocess.run([o.engine.resolve(),str(o.height)],input=req,text=True,check=True,capture_output=True)
    counts=[];hits=0
    for line in proc.stdout.splitlines():
        typ,*rest=line.split();v=list(map(int,rest))
        if typ=='block':counts.append(v);continue
        i,n,d=v;t=F(n,d);m=ms[i];assert pyth(t) and pyth(t*m);direct[m].add(t);hits+=1
    groups={};reports=[];measure=time.monotonic()
    for m in ms:
        values,n=expand(m,direct[m],o.bits,3,10,o.basis)
        groups[m]=values;reports.append(dict(multiplier=str(m),directed_seed_points=len(direct[m]),basis=n,expanded=len(values),
            sha256=sha256(('\n'.join(map(str,values))+'\n').encode()).hexdigest()))
    expanded=time.monotonic();marks=[];ws=[];seen=set();totalL=totalR=both=bridges=0;hist=defaultdict(int)
    def extension(a,b):
        trial=set()
        for x,y in combinations(a,2):
            third=next(t for t in a if t not in (x,y))
            for v in groups[y/x]:
                z=v/x
                if z not in b and z not in trial and pyth(z*third):trial.add(z)
        return sorted(trial)
    def save(L,R,source):
        l=sorted(L);r=sorted(R)
        rows=[F(0),*[1/(z*z) for z in l]];cols=[F(0),*[z*z for z in r]]
        assert all(rational_square(x+y) for x in rows for y in cols)
        if len(rows)==len(cols)==5:
            w=certificate(rows,cols);print('FIVE',json.dumps(w),flush=True);ws.append(w);return
        if len(rows)>len(cols):rows,cols=cols,rows
        key=tuple(sorted(x/max(cols) for x in cols)),tuple(sorted(x/max(cols) for x in rows))
        if key in seen:return
        seen.add(key);marks.append(normalize(cols,rows,dict(source='two-sided elliptic lift of a 3x3 multiplicative core',index=source,scales=list(map(str,l)),directions=list(map(str,r)))))
    for ix,(L,R) in enumerate(sorted(cores)):
        le=extension(R,L);re=extension(L,R)
        totalL+=len(le);totalR+=len(re);both+=bool(le and re);hist[f'{len(le)},{len(re)}']+=1
        for l in le:save([*L,l],R,ix)
        for r in re:save(L,[*R,r],ix)
        for l in le:
            for r in re:
                bridges+=1
                if pyth(l*r):save([*L,l],[*R,r],ix)
    result=dict(inputs=sources,canonical_cores=len(cores),direct_height=o.height,elliptic_coordinate_bit_limit=o.bits,basis_limit=o.basis,multiples=10,
                input_multipliers=len(ms),direct_request_sha256=sha256(req.encode()).hexdigest(),direct_output_sha256=sha256(proc.stdout.encode()).hexdigest(),
                direct_points=hits,blocks=counts,multiplier_families=reports,left_extensions=totalL,right_extensions=totalR,both_sides=both,
                bridge_tests=bridges,extension_histogram=hist,marked_charts=len(marks),witnesses=ws,initial_seconds=measure-start,elliptic_seconds=expanded-measure,elapsed_seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(marks,indent=2)+'\n')
    print({k:result[k] for k in ['canonical_cores','input_multipliers','left_extensions','right_extensions','both_sides','bridge_tests','marked_charts','witnesses']},flush=True)
if __name__=='__main__':main()
