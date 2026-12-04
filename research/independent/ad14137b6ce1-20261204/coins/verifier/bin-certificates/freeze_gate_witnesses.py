"""Extract a direct fixed witness per middle-height gate; no candidate search in verification."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from pathlib import Path
import gzip,json,sys

HERE=Path(__file__).resolve().parent
JOINS=HERE.parents[1]/'joins'
sys.path.insert(0,str(JOINS))
from chord_price import data,cover,volumes
from low_prefix_windows import low_hist
from verify_middle_startup import data_sources,starting_rooms,bridge_guard

def read(p):return json.loads(p.read_bytes())
def digest(p):return sha256(p.read_bytes()).hexdigest()
def phi(a,p):
    t=(a+p-1)//p
    return t*a-p*t*(t-1)//2

def price_total(groups,R,K,p):
    ret=K*p
    for A,B,S,num in groups:
        a,b=sorted((A,B))
        if a==b:
            val=R*phi(64*a,p)
        else:
            val=((R*b-S)*phi(64*a,p)+(S-R*a)*phi(64*b,p))//(b-a)
        ret+=num*val
    return ret

def main():
    f=JOINS/'middle-startup-choices-16-79.json';frozen=read(f)
    for path,stamp in frozen['source_sha256'].items():assert digest(JOINS/path)==stamp
    counts,pressures=data_sources(79)
    @cache
    def bad(h,l,source):
        if source=='quarter':assert l<=4*h-9;return 0
        if source=='common-pressure':return ((1<<25)*237**l)//(20**l<<(12*h))
        for v,p in counts.get((h,l),()):
            if p==source:return v
        for p,t,d in pressures:
            if p==source:return d[l]>>(t*(h-1))
        raise AssertionError((h,l,source))
    lower=starting_rooms()
    small=JOINS/'sequential-startup-through-15.json'
    lower.update({int(q):{int(s):F(v['room']) for s,v in rs.items()} for q,rs in read(small)['rows'].items()})
    @cache
    def room(q,j):
        if 64*q<=7*j:
            return min(F(3,64),lower[q].get(j,F(3,64)))
        return lower[q][j]
    used=Counter();f2=JOINS/'middle-startup-receipt-16-79.json';trace=sha256();rows_out={}
    @cache
    def weights(s,m):return sum(volumes(s,m))
    for sh,rows in frozen['choices'].items():
        h=int(sh);m=h-1;future=F(3,64);lower[h]={};out=[]
        for r in rows:
            s,kind=r[:2];B=1<<s;M=weights(s,m)
            phase=max(room(q,s-h+q+1) for q in range(3,h))
            info=[]
            if kind=='fp':
                W=(4**(2*m+1)-1)//3+2*M*M+1;base=max(phase,future);mode='F'
            else:
                l,w=r[2:4];D=1<<l;W=1<<w
                if kind=='br':
                    assert l<bridge_guard(h);nb=0
                    reserve=F(3*D,2*B)+max((room(q,s-l+bridge_guard(q)) for q in range(3,h) if bridge_guard(q)<=l),default=F(0))
                else:
                    nb=bad(h,l,r[4])
                    reserve=F(4*D,3*B)+max(room(q,s-l+2*q-2) for q in range(3,h))
                base=max(phase,future,reserve)
                if w<l:
                    assert not nb
                    hist=low_hist(s,m,l,W,base);assert sum(x*n for x,n in hist.items())<W
                    mode='L';info=[int((3-base)*(1<<(s-l)))]
                else:
                    R=1<<(w-l);K=2*nb
                    # Fast uniform endpoint gate, reused from the slab.
                    dd=(w-m+1)//m;top=dd*dd
                    if not nb and 2*M<D:
                        mode='Z'
                    elif 2*M<D and dd>=2 and (R*(D-2*M)**2*top**(s-w)*(top-1)>
                        8*nb*volumes(w,m)[m]**2*(top+1)**(s-w)*top):
                        mode='G'
                    else:
                        R,groups,S1,S2=data(s,m,l,w)
                        if not nb:
                            assert S1<W;mode='E'
                        elif S1<W and 2*K*S2<(W-S1)**2:mode='Q'
                        elif S1<2*W and (8*K+(4<<(s-l)))*S2<(2*W-S1)**2:mode='C'
                        else:
                            ub,p=cover(s,m,l,w,nb)
                            assert ub<W and p and price_total(groups,R,K,p)<64*W
                            mode='P';info=[str(p)]
            used[mode]+=1;out.append([mode,*info])
            future=base+F(W+(1<<h),B);lower[h][s]=future
            trace.update(f'{h},{s},{future}\n'.encode())
        rows_out[h]=out
    assert trace.hexdigest()==read(f2)['rows_sha256']
    result={'scope':'fixed witness for every previously frozen selected h16..79 gate; search-free verification',
            'stage_count':sum(used.values()),'usage':dict(used),'room_trace':trace.hexdigest(),'input_sha256':{p.name:digest(p) for p in (f,f2,small)},'witnesses':rows_out}
    payload=(json.dumps(result,separators=(',',':'))+'\n').encode()
    dest=HERE/'middle-gate-witnesses-16-79.json.gz';dest.write_bytes(gzip.compress(payload,mtime=0))
    print('Witnesses',sorted(used.items()),'compressed bytes',dest.stat().st_size,'sha256',digest(dest))
if __name__=='__main__':main()
