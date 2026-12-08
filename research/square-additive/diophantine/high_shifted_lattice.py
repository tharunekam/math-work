"""Use certified outside points as shifts of the four marked rows on higher asymmetric charts."""
import os
import argparse,gzip,json,math,subprocess,time
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from collections import defaultdict
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_elliptic import plus
from high_coset_generators import curve_rows
from marked_census import read_census
from marked_four_lattice import good,small_relations
from pyth_elliptic_box import modpoint,modrat,rational_multiple,reduce
from transpose_search import rational_square

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ['points','maps','certified','binary','out','census']:ap.add_argument('--'+k,type=Path,required=True)
    for n,d in [('bound',15),('depth',9),('primes',21),('extra-primes',32),('batch',40),('maximum',8)]:ap.add_argument('--'+n,type=int,default=d)
    ap.add_argument('--fourth-only',type=int,choices=[0,1]);ap.add_argument('--digest-only',action='store_true');o=ap.parse_args();start=time.monotonic()
    gs,info=read_census(o.census);rows=list(curve_rows(o.points,o.maps));cert=json.loads(gzip.decompress(o.certified.read_bytes()))
    assert cert['maps_sha256']==sha256(o.maps.read_bytes()).hexdigest() and cert['points_sha256']==sha256(o.points.read_bytes()).hexdigest()
    ps=[p for p in range(11,2000) if all(p%d for d in range(2,math.isqrt(p)+1))]
    work=[]
    for i,entries in sorted(cert['outside'].items(),key=lambda kv:int(kv[0])):
        i=int(i);arr=rows[i][3];sort_key=lambda c:(max(arr[c[0]][0].numerator.bit_length(),arr[c[0]][0].denominator.bit_length()),arr[c[0]][0])
        for k,p,size in sorted(entries,key=sort_key)[:o.maximum]:work.append((i,k,p,size))
    input_h=sha256();raw_h=sha256();out=[];new={};full=[];nativetime=0;out_counts=defaultdict(int)
    raw_path=Path(str(o.out)+'.raw.gz')
    with (Path(os.devnull) if o.digest_only else raw_path).open('wb') as rawf,gzip.GzipFile(fileobj=rawf,filename='',mode='wb',mtime=0) as zipout:
        for pos in range(0,len(work),o.batch):
            jobs={};texts=[];basecache={}
            for ix,(i,k,wp,size) in enumerate(work[pos:pos+o.batch],pos):
                _,gid,(l,r,a,b),pts,(scale,shift)=rows[i];Q=pts[k]
                if o.fourth_only is not None:a=b=(a,b)[o.fourth_only]
                if i not in basecache:
                    fib=[]
                    for p in ps:
                        if any(z.denominator%p==0 for z in (l,r,a,b)):continue
                        q,d,g,h=[modrat(z,p) for z in (l,r,a,b)]
                        if not q or not d or q==d:continue
                        fib.append((p,q,d,g,h,[modpoint(P,p) for P in pts[:4]]))
                        if len(fib)==o.primes+o.extra_primes:break
                    basecache[i]=fib
                fib=basecache[i];jobs[ix]=(i,k,fib);texts.append(f'{ix} {o.primes}')
                for p,lm,rm,am,bm,base in fib[:o.primes]:
                    arr=[*base,modpoint(Q,p)]
                    nums=[p,lm,rm,am,bm,*[v for P in arr for v in ((-1,0) if P is None else P)]]
                    texts.append(' '.join(map(str,nums)))
            buf=('\n'.join(texts)+'\n').encode();input_h.update(buf);nt=time.monotonic()
            raw=subprocess.check_output([o.binary.resolve(),str(o.bound),str(o.depth),'0','--coset'],input=buf);nativetime+=time.monotonic()-nt;zipout.write(raw);raw_h.update(raw)
            passes=defaultdict(list);summ={}
            for line in raw.decode().splitlines():
                ty,*v=line.split();v=list(map(int,v));ix=v[0]
                if ty=='p':passes[ix].append((tuple(v[1:5]),v[5]));continue
                assert ty=='g' and len(passes[ix])==v[1];summ[ix]=v[1]
            assert jobs.keys()==summ.keys()
            for ix,(i,k,fib) in jobs.items():
                _,gid,(l,r,a,b),pts,(scale,shift)=rows[i];Q=pts[k];quad=l+r;lin=l*r;known=gs[gid]['known'];cols=[F(z*z) for z in gs[gid]['roots']]
                rel=small_relations(pts[:4],quad,lin,3) if len(passes[ix])>4 else [];seen=set();exact=0;match=set()
                for vec,br in passes[ix]:
                    v=reduce(vec,rel,False)
                    if (v,br) in seen:continue
                    seen.add((v,br))
                    if not good(v,br,fib[o.primes:],Q):continue
                    exact+=1;T=Q
                    for n,P in zip(v,pts):T=plus(T,rational_multiple(P,n,quad,lin),quad,lin)
                    if T is None or (br and not T[0]):continue
                    assert T[1]*T[1]==T[0]*(T[0]+l)*(T[0]+r)
                    X=lin/T[0] if br else T[0]
                    if not all(rational_square(X+y) for y in (0,l,r)):continue
                    S=scale*X+shift;hits=[j for j,c in enumerate(cols) if rational_square(S+c)]
                    if len(hits)<(4 if o.fourth_only is not None else 5):continue
                    match.add(S)
                    if S in known:continue
                    if len(hits)==5:
                        w=certificate([*known,S],cols);full.append(w);print('FIVE',gid,vec,br,json.dumps(w),flush=True)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(full)+'\n')
                    elif (gid,S) not in new:
                        new[gid,S]=normalize([*known,S],[cols[j] for j in hits],dict(source='outside-generator elliptic coset',grid=gid,source_compact_roots=gs[gid]['roots'],additional_offset=str(S),matching_columns=hits,curve=i,point=k,coefficients=vec,torsion=br))
                out.append([i,k,summ[ix],len(seen),exact,len(match)])
                for key,val in zip(('native','reduced','exact','matches'),out[-1][2:]):out_counts[key]+=val
            if pos%(100*o.batch)==0:print('groups',pos,'of',len(work),flush=True)
    st=dict(charts=cert['charts'],outside_generators_selected=len(work),presentations=len(set(i for i,*v in work)),cube_bound=o.bound,fourth_bound=o.depth,
        vectors=len(work)*(2*o.bound+1)**3*(2*o.depth+1),native_good_primes=o.primes,extra_good_primes=o.extra_primes,maximum_outside_per_curve=o.maximum,
        selected_extra=o.fourth_only,input_sha256=input_h.hexdigest(),raw_sha256=raw_h.hexdigest(),raw_retained=not o.digest_only,prime_certificate_sha256=sha256(o.certified.read_bytes()).hexdigest(),
        cumulative_counts=dict(out_counts),native_seconds=nativetime,seconds=time.monotonic()-start,records=out,near_rows=len(new),witnesses=full)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(list(new.values()),separators=(',',':'))+'\n')
    print('shifted',len(work),'vectors',st['vectors'],'counts',dict(out_counts),'near',len(new),'fifth',len(full),flush=True)
if __name__=='__main__':main()
