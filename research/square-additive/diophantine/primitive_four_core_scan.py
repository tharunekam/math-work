"""Generate bounded two-anchor 4x4 cores and solve every rational unrestricted completion quartic."""
import argparse,gzip,json,subprocess,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_plan import cores
from asymmetric_report import certificate
from collective_four_cores import encode
from complete_four_by_four import search_one
from transpose_search import rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--binary',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--lo',type=int,default=0);p.add_argument('--hi',type=int,required=True);p.add_argument('--q',type=int,required=True)
    o=p.parse_args();start=time.monotonic();given,_=cores(o.hi);given=[v for v in given if o.lo<v[3]<=o.hi]
    work=(''.join(' '.join(map(str,c))+'\n' for c in given)).encode();ih=sha256(work).hexdigest();rh=sha256();seen=set();done=set();observed=Counter();counts=Counter();ws=[];details=[];mod=Counter();results=sha256()
    batch_size=64
    with Path(str(o.out)+'.jsonl.gz').open('wb') as wf,gzip.GzipFile(filename='',fileobj=wf,mode='wb',mtime=0) as dest:
        for step in range(0,len(given),batch_size):
            batch=given[step:step+batch_size];buf=(''.join(' '.join(map(str,c))+'\n' for c in batch)).encode()
            raw=subprocess.check_output([o.binary.resolve(),str(o.q)],input=buf);rh.update(raw)
            for line in raw.decode().splitlines():
                tag,*f=line.split();a,b,c,d=map(int,f[:4]);base=(a,b,c,d)
                if tag=='base':
                    h,k,e,n=map(int,f[4:]);assert base not in done and n==observed[base]
                    done.add(base);counts.update(anchor_bases=1,extra_rows=h,extra_columns=k,square_edges=e)
                    continue
                assert tag=='grid';observed[base]+=1;counts['raw_four_by_four']+=1
                r1,r2,c1,c2=map(F,f[4:]);rr=[F(0),F(c*c-a*a),r1,r2];cc=[F(a*a),F(b*b),c1,c2]
                assert len(set(rr))==len(set(cc))==4 and all(rational_square(t+x) for t in rr for x in cc)
                canon=encode(rr,cc)
                if canon in seen:continue
                seen.add(canon);dest.write(canon+b'\n');u,v=json.loads(canon)
                for orientation,(ts,bs) in enumerate(((u,v),(v,u))):
                    ts=tuple(map(F,ts));bs=tuple(map(F,bs));pol,roots,prime,candidates=search_one(ts,bs)
                    counts['oriented']+=1;counts['rational_roots']+=len(roots);counts['valid_columns']+=len({x for x,y,z in candidates});mod[prime]+=1
                    results.update((json.dumps([u,v,orientation,list(map(str,pol)),prime,list(map(str,roots))],separators=(',',':'))+'\n').encode())
                    if roots:details.append([list(base),u,v,orientation,list(map(str,pol)),list(map(str,roots)),[[str(C),str(w),ok] for C,w,ok in candidates]])
                    for C,w,ok in candidates:
                        if C in bs or w in ts or not ok:continue
                        cert=certificate([*ts,w],[*bs,C]);ws.append(cert);print('FIVE',json.dumps(cert),flush=True)
                        Path(str(o.out)+'.fifth.json').write_text(json.dumps(ws)+'\n')
            if (step//batch_size)%24==0:print('cores',step,'of',len(given),'rectangles',len(seen),'5',len(ws),flush=True)
    assert done==set(given)
    st=dict(height_range=[o.lo+1,o.hi],root_denominators=[1,o.q],plan_sha256=ih,native_sha256=rh.hexdigest(),counts=counts,unoriented_four_cores=len(seen),root_cases=details,
            prime_obstructions=mod,pair_results_sha256=results.hexdigest(),witnesses=ws,seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(dict(counts),len(seen),'full',len(ws),flush=True)
if __name__=='__main__':main()
