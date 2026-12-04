"""Serialize layered exact-cost supersets and validate all physical row inclusions."""
from functools import lru_cache
from pathlib import Path
import hashlib,json,sys,time,zlib
from budget_cap import run
from certify_caps import varint
from verify_row_mdd import Input


def encode(d,front,B):
    retained=d.retained();ids={0:0,1:1}
    out=bytearray(b'WCF1');out.extend(varint(d.h));out.extend(varint(B));out.extend(varint(len(retained)))
    for n in retained:
        kids=d.nodes[n];flag=sum(1<<i for i,c in enumerate(kids) if c)
        out.append(flag)
        for c in kids:
            if c:out.extend(varint(ids[c]))
        ids[n]=len(ids)
    for f in front:
        assert len(f)==B+1
        for n in f:out.extend(varint(ids[n]))
    return bytes(out)
def read(data):
    assert data[:4]==b'WCF1';s=Input(data[4:]);h=s.nat();B=s.nat();n=s.nat()
    assert 1<=h<=16 and B in (2,3,4)
    nodes=[None,None];lev=[0,0];canonical={}
    for _ in range(n):
        mask=s.byte();assert 1<=mask<16
        kids=tuple(s.nat() if mask>>i&1 else 0 for i in range(4))
        assert all(c<len(nodes) for c in kids) and all(c>0 for i,c in enumerate(kids) if mask>>i&1)
        levels={lev[c] for c in kids if c};assert len(levels)==1
        l=1+levels.pop();assert (l,kids) not in canonical and l<=h+2
        canonical[l,kids]=len(nodes);nodes.append(kids);lev.append(l)
    front=[[s.nat() for _ in range(B+1)] for _ in range(17)]
    s.end()
    assert all(n<len(nodes) and (n==0 or lev[n]==h+2) for row in front for n in row)
    blank=1
    for l in range(1,h+3):blank=canonical[l,(blank,0,0,0)]
    assert front[0]==[blank]+[0]*B
    return h,B,nodes,lev,front

def verify(raw):
    h,B,nodes,lev,front=read(raw)
    tiles=[(0,0,0)]
    for top in (0,2):
        for col in (0,2):
            tiles.append(tuple(sum(1<<y for y in range(3) if x==top or y==col) for x in range(3)))
    @lru_cache(None)
    def step(q,inside,pair):
        moves=set()
        for t,m,b in (tiles if inside else tiles[:1]):
            if (q%8)&t or (q//8)&m:continue
            g=(q%8)|t;x,y,z=g%2,g//2%2,g//4
            u,v=pair%2,pair//2
            if x&u or y&v:continue
            moves.add(((v|y)+2*z,(q//8|m)+8*b,int(inside and not(u|x))))
        return sorted(moves)
    @lru_cache(None)
    def included(a,b,q,rem):
        if not a or rem<0:return True
        if a==1:return q!=0 or rem!=0 or b==1
        for i,c in enumerate(nodes[a]):
            if not c:continue
            for out,t,charge in step(q,lev[a]>2,i):
                if not included(c,nodes[b][out] if b else 0,t,rem-charge):return False
        return True
    obligations=0
    for old,new in zip(front,front[1:]):
        for used,a in enumerate(old):
            for v in range(B-used+1):
                assert included(a,new[used+v],0,v)
                obligations+=1
    assert front[15][:2]==[0,0] and front[16][:2]==[0,0]
    @lru_cache(None)
    def compatible(a,b,charged):
        if not a or not b or charged<0:return 0
        if a==1:return int(b==1 and charged==0)
        out=0
        for d,ca in enumerate(nodes[a]):
            if not ca:continue
            for e,cb in enumerate(nodes[b]):
                if not cb:continue
                pairs=((d%2,e//2),(d//2,e%2))
                if any(w and v for w,v in pairs):continue
                cost=sum(not (w or v) for w,v in pairs) if lev[a]>2 else 0
                out+=compatible(ca,cb,charged-cost)
        return out
    four_count=compatible(front[16][2],front[15][2],0)
    if h>=11:assert four_count==0
    if h==9:assert four_count==54
    strata={}
    if B>=3:
        for w,e in ((2,2),(2,3),(3,2)):
            strata[str((w,e))]=compatible(front[16][w],front[15][e],5-w-e)
        if h==16:assert list(strata.values())==[7,9,14]
    return dict(height=h,nodes=len(nodes)-2,half_budget=B,columns=16,raw_inclusions=obligations,
                checked_row_obligations=included.cache_info().currsize,moves=step.cache_info().currsize,
                seam_obligations=compatible.cache_info().currsize,five_hole_endpoint_counts=strata,
                four_hole_endpoint_count=four_count,empty_zero_hole_seam=(four_count==0))
def main():
    action,packet_name,out=sys.argv[1:];p=Path(packet_name)
    if action.startswith('make'):
        args=list(map(int,action.split('-')[1:]));B=args[0];height=args[1] if len(args)>1 else 16
        d,front,_=run(height,B,True);raw=encode(d,front,B)
        p.write_bytes(zlib.compress(raw,9))
    else:raw=zlib.decompress(p.read_bytes())
    started=time.monotonic();r=verify(raw);wire=p.read_bytes()
    r.update(raw_bytes=len(raw),compressed_bytes=len(wire),raw_sha256=hashlib.sha256(raw).hexdigest(),
             file_sha256=hashlib.sha256(wire).hexdigest(),verification_seconds=time.monotonic()-started)
    Path(out).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
if __name__=='__main__':main()
