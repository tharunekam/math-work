"""Run from a W102 checkout with the pinned objects and the two adjacent JSON files."""
import base64
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import zlib
from collections import defaultdict

N=2187
BASE='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/'
ARCHIVE=Path(__file__).resolve().parent
rows=['010000','000010','211222','001000','100000','011111','000000','000100','000001']
phases=[2,2,0,2,0,1,0,0,1]
spec='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split()

def git(pin,path):
    return json.loads(subprocess.check_output(['git','show',pin+':'+path]))
def decode(obj,payload,expected):
    b=zlib.decompress(base64.b64decode(obj[payload]))
    assert hashlib.sha256(b).hexdigest()==obj[expected]
    return b
def add(x,y,k=1):
    out=0
    for i in range(7):
        x,a=divmod(x,3);y,b=divmod(y,3);out+=((a+k*b)%3)*(3**i)
    return out
def neg(a):return add(0,a,-1)
def rep(a):return min(a,neg(a))
def main():
    master=json.loads((ARCHIVE/'absolute-665559.json').read_bytes())
    native=json.loads((ARCHIVE/'native-59415.json').read_bytes())
    live=decode(native,'native_zlib_base64','native_sha256')
    assert sum(x.bit_count() for x in live)==59415
    bank=git('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',BASE+'native-59984-physical.json')
    tables=decode(bank,'grouped_zlib_base64','grouped_sha256')
    signed=decode(master,'bitmask_zlib_base64','bitmask_sha256')
    old=bytearray(signed);marked=defaultdict(list)
    points=[3*int(r,3)+z for r,z in zip(rows,phases)]
    for key,m,h,hit,count,groups,original in master['cases']:
        d,t=divmod(key,N);sides={d,rep(add(d,t)),rep(add(d,t,-1))}
        assert t and len(sides)==3 and min(sides)==d and hit==[h]
        a,b,c=[points[int(x)] for x in spec[m]]
        h0=rep(add(a,add(b,add(c,1))))
        assert h==h0 and h in sides|{rep(t)}
        marked[m].append((d,t,h,original,count))
        for p in sides:
            v=N*p+t;assert old[v//8]&(1<<(v%8));old[v//8]^=1<<(v%8)
    assert hashlib.sha256(old).hexdigest()=='a516d505515db974d815311e085cc85208feb9bef5757a54aeefe25908285b8c'
    pos=0;checked=0
    for m in range(36):
        mark,ng=struct.unpack_from('<BH',tables,pos);pos+=3;assert mark==m
        all_rows=[]
        for _ in range(ng):
            *g,n=struct.unpack_from('<14H',tables,pos);pos+=28
            for _ in range(n):
                idx,*q=struct.unpack_from('<HBBBI',tables,pos);pos+=9
                pal=[0]+[g[h%16] if h<16 else neg(g[h%16]) for h in q[:3]]
                all_rows.append((idx,dict(zip(g,[pal[(q[3]>>(2*i))&3] for i in range(13)]))))
        for a,t,h,expect,count in marked[m]:
            prior=[];n=0
            for i,tab in all_rows:
                if tab.get(a)==t:prior.append(i)
                if not live[1024*m+i//8]&(1<<(i%8)):continue
                assert h in tab and tab[h]!=0 and tab.get(a)!=t
                n+=1
            assert n==count and sorted(prior)==sorted(expect) and prior
            checked+=n
    assert pos==len(tables) and len(master['cases'])==25 and master['signed_cells']==665559
    print(json.dumps(dict(whole_orbits=25,distinct_signed_cells=75,candidate_tables_checked=checked,rooted_specimen=323,after_sha256=hashlib.sha256(signed).hexdigest())))
if __name__=='__main__':main()
