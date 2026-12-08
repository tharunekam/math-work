"""Check signed coefficient shells on four known rows of the five-square elliptic intersections."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import gzip,json,math,subprocess,time
from pathlib import Path
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import root
from exotic_elliptic import plus
from pyth_elliptic_box import modpoint,modrat,rational_multiple,reduce
from transpose_search import rational_square
from marked_census import read_census

def census(additional):
    from zero_corner_charts import load_census
    r,_=load_census()
    for f in additional:
        for j,row in enumerate(json.loads(f.read_bytes())):add(r,row,dict(source=f.name,index=j))
    assert not r.witnesses
    return r.grids

def datum(grid,pair,prime_list,number,one_extra=None):
    cols=[F(n*n) for n in grid['roots']];known=sorted(grid['known']);assert len(known)==4
    dif=[q-cols[0] for q in cols[1:]];i,j=pair;l,r=dif[i],dif[j]
    a,b=[diff for k,diff in enumerate(dif) if k not in pair]
    if one_extra is not None:a=b=(a,b)[one_extra]
    quad=l+r;lin=l*r
    base=[]
    for shift in known:
        X=cols[0]+shift
        P=(X,root(X)*root(X+l)*root(X+r))
        assert P[1]*P[1]==X*(X+l)*(X+r);base.append(P)
    result=[]
    for p in prime_list:
        if any(q.denominator%p==0 for q in (l,r,a,b)):continue
        ul,ur,ua,ub=[modrat(z,p) for z in (l,r,a,b)]
        if not ul or not ur or ul==ur:continue
        result.append((p,ul,ur,ua,ub,[modpoint(P,p) for P in base]))
        if len(result)==number:break
    assert len(result)==number
    return (cols,known,dif,l,r,quad,lin,base,result)

def neg(T):return None if T is None else (T[0],-T[1])
def small_relations(base,quad,lin,h):
    pts=[[rational_multiple(P,k,quad,lin) for k in range(-h,h+1)] for P in base]
    low=defaultdict(list)
    for a,A in enumerate(pts[0]):
        for b,B in enumerate(pts[1]):low[plus(A,B,quad,lin)].append((a-h,b-h))
    rel=[]
    for c,C in enumerate(pts[2]):
        for d,D in enumerate(pts[3]):
            for a,b in low.get(neg(plus(C,D,quad,lin)),[]):
                v=(a,b,c-h,d-h)
                if v>(0,0,0,0):rel.append(v)
    return sorted(rel,key=lambda z:sum(i*i for i in z))

def pplus(P,Q,p,quad,lin):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and (y+v)%p==0:return None
    t=((3*x*x+2*quad*x+lin)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(t*t-quad-x-u)%p
    return z,(t*(x-z)-y)%p

def good(v,branch,extra,shift=None):
    for p,l,r,a,b,pts in extra:
        lin=l*r%p;quad=(l+r)%p;T=modpoint(shift,p)
        for k,P in zip(v,pts):
            if P is None:continue
            if k<0:k=-k;P=(P[0],-P[1]%p)
            while k:
                if k%2:T=pplus(T,P,p,quad,lin)
                if k>1:P=pplus(P,P,p,quad,lin)
                k//=2
        if T is None or (branch and T[0]==0):continue
        X=lin*pow(T[0],-1,p)%p if branch else T[0]
        if any(pow((X+d)%p,(p-1)//2,p)==p-1 for d in (0,l,r,a,b)):return False
    return True

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--additional',type=Path,nargs='*',default=[]);ap.add_argument('--census-file',type=Path);ap.add_argument('--digest-only',action='store_true')
    ap.add_argument('--binary',type=Path,required=True);ap.add_argument('--out',type=Path,required=True)
    for n,default in [('bound',31),('depth',11),('exclude',10),('start',0),('stop',3596),('primes',23),('extra-primes',27),('batch',24)]:ap.add_argument('--'+n,type=int,default=default)
    ap.add_argument('--one-extra',type=int,choices=[0,1]);ap.add_argument('--pairs',type=int,nargs='+',default=list(range(6)))
    o=ap.parse_args();start=time.monotonic();assert not (o.census_file and o.additional)
    gs=read_census(o.census_file)[0] if o.census_file else census(o.additional)
    pairs=list(combinations(range(4),2))
    assert 0<=o.start<o.stop<=len(gs)
    work=[(k,j) for k in range(o.start,o.stop) for j in sorted(set(o.pairs))];ps=[p for p in range(11,2000) if all(p%d for d in range(2,math.isqrt(p)+1))]
    outrows=[];witness=[];near={};rawsha=sha256();inputsha=sha256();nativesec=0;totalvec=(((2*o.bound+1)**3*(2*o.depth+1)-1)-((2*o.exclude+1)**4-1))//2
    from contextlib import nullcontext
    stream=nullcontext(None) if o.digest_only else gzip.GzipFile(filename=str(o.out)+'.raw.gz',mode='wb',mtime=0)
    with stream as comp:
        for pos in range(0,len(work),o.batch):
            jobs={};lines=[]
            for gid,j in work[pos:pos+o.batch]:
                tag=gid*6+j;z=datum(gs[gid],pairs[j],ps,o.primes+o.extra_primes,o.one_extra);jobs[tag]=z
                lines.append(f'{tag} {o.primes}')
                for p,l,r,a,b,pts in z[-1][:o.primes]:
                    nums=[p,l,r,a,b,*[v for P in pts for v in ((-1,0) if P is None else P)]]
                    lines.append(' '.join(map(str,nums)))
            req=('\n'.join(lines)+'\n').encode();inputsha.update(req);nt=time.monotonic()
            raw=subprocess.check_output([o.binary.resolve(),str(o.bound),str(o.depth),str(o.exclude)],input=req);nativesec+=time.monotonic()-nt
            if comp is not None:comp.write(raw)
            rawsha.update(raw);passes=defaultdict(list);summ={}
            for line in raw.decode().splitlines():
                typ,*v=line.split();v=list(map(int,v));idx=v[0]
                if typ=='p':passes[idx].append((tuple(v[1:5]),v[5]));continue
                assert typ=='g' and v[1]==len(passes[idx]);summ[idx]=v[1]
            assert jobs.keys()==summ.keys()
            for tag,z in jobs.items():
                cols,known,diffs,l,r,quad,lin,base,local=z
                rel=small_relations(base,quad,lin,3) if len(passes[tag])>3 else []
                seen=set();mat=set();exact=0
                for vec,br in passes[tag]:
                    v=reduce(vec,rel);key=v,br
                    if key in seen:continue
                    seen.add(key)
                    if not good(v,br,local[o.primes:]):continue
                    exact+=1;T=None
                    for k,P in zip(v,base):T=plus(T,rational_multiple(P,k,quad,lin),quad,lin)
                    if T is None:continue
                    assert T[1]*T[1]==T[0]*(T[0]+l)*(T[0]+r)
                    if br and not T[0]:continue
                    X=lin/T[0] if br else T[0]
                    hits=[k for k,d in enumerate([0,*diffs]) if rational_square(X+d)]
                    if len(hits)<(4 if o.one_extra is not None else 5):continue
                    shift=X-cols[0];mat.add(shift)
                    if len(hits)==4 and shift not in known:
                        key=tag//6,shift
                        if key not in near:
                            near[key]=normalize([*known,shift],[cols[h] for h in hits],dict(source='four-generator elliptic translate',grid=tag//6,source_compact_roots=gs[tag//6]['roots'],pair=pairs[tag%6],coefficients=vec,torsion=br,additional_offset=str(shift),matching_columns=hits))
                    if len(hits)==5 and shift not in known:
                        cert=certificate([*known,shift],cols);info=dict(grid=tag//6,pair=pairs[tag%6],coefficients=vec,torsion=br,shift=str(shift),certificate=cert)
                        print('FIVE',json.dumps(info),flush=True);witness.append(info)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(witness,indent=2)+'\n')
                # If the box includes the origin neighbourhood, every individually marked finite point must survive.
                if o.exclude==0:assert set(known)<=mat
                outrows.append([tag//6,tag%6,summ[tag],len(seen),exact,len(mat)])
            if pos%max(100*o.batch,1)==0:print('batches',pos//o.batch,'of',(len(work)+o.batch-1)//o.batch,flush=True)
    st=dict(census=len(gs),selected_fourth=o.one_extra,distinct_four_cell_extensions=len(near),first=o.start,stop=o.stop,source_pairs=o.pairs,first_three_bound=o.bound,fourth_bound=o.depth,inner_bound_excluded=o.exclude,
            vectors_per_presentation=totalvec,vectors=len(work)*totalvec,presentations=len(work),native_good_primes=o.primes,additional_good_primes=o.extra_primes,
            input_sha256=inputsha.hexdigest(),raw_sha256=rawsha.hexdigest(),native_seconds=nativesec,seconds=time.monotonic()-start,records=outrows,
            record_fields=['grid','pair','native_survivors','reduced_candidates','exact_evaluations','distinct_final_offsets'],witnesses=witness)
    if o.one_extra is not None:Path(str(o.out)+'.seeds.json').write_text(json.dumps(list(near.values()),separators=(',',':'))+'\n')
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n')
    print(len(work),'presentations',st['vectors'],'vectors',sum(row[2] for row in outrows),'survivors',len(witness),'witnesses',flush=True)
if __name__=='__main__':main()
