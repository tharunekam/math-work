"""Scan the primitive Vieta families using the previously tested bounded Pell enumerator."""
from pathlib import Path
from math import gcd,isqrt,prod
import hashlib,json,resource,sys
D=Path(__file__).resolve().parent
OLD=D.parent/'elliptic-search'
sys.path.insert(0,str(OLD))
from cf_hybrid import scan
from cf_partial import local
H=50
def hd(b):return hashlib.sha256(b).hexdigest()
def roster():
    rows={(1,3,4):(-1,1,2)}
    for k in range(151):
        nmax=50 if k==0 else 12
        u=[0,1]
        for _ in range(2*nmax):u.append((k+2)*u[-1]-u[-2]+2)
        for n in range(2,nmax+1):
            for m in range(1,n):
                if gcd(m,n)!=1:continue
                a,b,c=(u[m],u[n],u[m+n])
                if b>5000 or c>10**8:continue
                assert 0<a<b<c and gcd(a,b,c)==1 and (a+b+c)**2-4*(a*b+a*c+b*c)==k*a*b*c
                assert sum(isqrt(x)**2==x for x in (a,b,c))>=2
                rows.setdefault((a,b,c),(k,m,n))
    return rows
def previous():
    prev={}
    for p in sorted(OLD.glob('*cf*.json'))+sorted(OLD.glob('new-*-cf*/*.json')):
        data=json.loads(p.read_bytes());data=data if isinstance(data,list) else [data]
        for r in data:
            if not isinstance(r,dict) or 'triple' not in r:continue
            good=(r.get('status')=='exhausted_to_bound' or r.get('blocked')==0 or 'bounded_x' in r and 'all_positive' in r)
            if good and int(r.get('bounded_x',r.get('xmax','0')))>=10**H:prev[tuple(r['triple'])]=str(p.relative_to(D.parent))
    return prev
def main():
    resource.setrlimit(resource.RLIMIT_CPU,(165,175))
    rows=roster();old=previous();todo=sorted(set(rows)-set(old),key=lambda t:(rows[t][0],max(t),t))
    print('generated',len(rows),'old',len(rows)-len(todo),'fresh',len(todo),flush=True)
    out=D/'lucas-cf50.jsonl';done=set()
    if out.exists():
        for l in out.read_text().splitlines():done.add(tuple(json.loads(l)['abc']))
    with out.open('a') as f:
        for abc in todo:
            if abc in done:continue
            a,b,c=abc;k,m,n=rows[abc];seed=[k//4] if k>0 and k%4==0 else []
            r=scan(a,b,c,seed,H);xs=r['all_positive']
            assert all(isqrt(prod(d*x+1 for d in abc))**2==prod(d*x+1 for d in abc) for x in xs)
            blob=(json.dumps(r,sort_keys=True,separators=(',',':'))+'\n').encode()
            rec={'abc':abc,'k':k,'indices':[m,n],'positive':xs,'squareclasses':r['num_k'],'locally_excluded':r['local_excluded'],'complete_norm_classes':len(r['classes']),'cf_record_sha256':hd(blob)}
            f.write(json.dumps(rec,separators=(',',':'))+'\n');f.flush()
            if len(xs)>=4:print('rich',abc,xs,flush=True)
            done.add(abc)
            if len(done)%100==0:local.cache_clear()
    print('complete',len(done),flush=True)
if __name__=='__main__':main()
