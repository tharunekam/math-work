"""Verify evidence for every discarded original choice in the selected compulsory native domain."""
import argparse
import hashlib
import itertools
import json
import struct
from collections import Counter
from functools import lru_cache
from pathlib import Path

def demand(p,msg):
    if not p:raise ValueError(msg)

N=2187
@lru_cache(maxsize=200000)
def plus(a,b):
    v=0
    for i in range(7):
        a,x=divmod(a,3);b,y=divmod(b,3);v+=(x+y)%3*3**i
    return v
def neg(a):return plus(a,a)
def rep(a):return min(a,neg(a))
def unsigned(a,b):return rep(plus(a,neg(b)))

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('data',type=Path);ap.add_argument('certificates',type=Path);ap.add_argument('output',type=Path)
    q=ap.parse_args()
    def get(name,sha):
        s=(q.data/name).read_bytes();demand(hashlib.sha256(s).hexdigest()==sha,name);return s
    phy=get('physical.u8','c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d')
    cls=get('classes.u32','00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')
    table=get('rows.bin','1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5')
    banned=get('negative.u8','96274a76c69ba4c3b7fbfc0ad3f0c7c54dc9ee226bf1cdfb72e7e7790b445c04')
    bare=get('bare.txt','797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635')
    fixed=dict(tuple(map(int,x.split())) for x in bare.splitlines())
    domains={s:set() for s in range(36)};bitmap=bytearray(36*1024)
    for line in (q.data/'authorized.tsv').read_text().splitlines():
        s,i=map(int,line.split());domains[s].add(i)
        b=s*8192+i;bitmap[b//8]|=1<<(b%8)
    demand(hashlib.sha256(bitmap).hexdigest()=='f22d3c5c3fe7215552c637a60a843391e68ece893dd71835346b8339ac349fa1','original fixed donor domain')
    bank={}
    for s,i,*cells in struct.iter_unpack('<BH26H',table):
        if i in domains[s]:bank[s,i]=dict(zip(cells[::2],cells[1::2]))
    def meets(x,y):
        shared=x.keys()&y.keys()
        return x==y or (len(shared)<=1 and all(x[p]==y[p]==0 for p in shared))
    out=[]
    for f in sorted(q.certificates.glob('m*-*.json')):
        b=f.read_bytes();r=json.loads(b)
        prefix=[tuple(x) for x in r['prefix']];mark=r.get('required',-1)
        terminal=r.get('contradiction')
        demand(prefix and prefix[0][0]==19 and len({s for s,i in prefix})==len(prefix),'distinct prefix marks')
        demand(all(s not in (7,mark) and i in domains[s] for s,i in prefix) and mark!=7,'eligible prefix')
        hosts=[bank[7,1352]]+[bank[key] for key in prefix]
        D=dict(fixed)
        for host in hosts:
            for axis,total in host.items():
                demand(axis not in D or D[axis]==total,'incompatible prefix signed tables')
                D[axis]=total
        new=set()
        def proved(p,tag):return phy[p]==tag or (p,tag) in new
        for x,y,z,w,tag in (terminal['steps'] if terminal is not None else r['prerequisite_steps']):
            demand(all(0<=p<len(phy) for p in (x,y,z,w)),'bounded physical address')
            demand(tag in (1,2) and len({x,y,z})==3 and x//N==y//N==z//N,'new signed line')
            demand(proved(x,1) and proved(y,tag),'new signed premises')
            demand(D.get(unsigned(x%N,y%N))==plus(plus(x%N,y%N),z%N),'new signed total')
            demand(0<=w<len(phy) and 0<=z<len(phy) and cls[4*w:4*w+4]==cls[4*z:4*z+4],'class equality')
            new.add((w,tag))
        if terminal is not None:
            ends=[(k//2,1+k%2) for k in terminal['literals']]
            demand(all(0<=p<len(phy) and proved(p,t) for p,t in ends),'unproved terminal')
            if terminal['terminal']=='opposite':
                demand(len(ends)==2 and ends[0][0]==ends[1][0] and {v for _,v in ends}=={1,2},'opposite signs')
            else:
                demand(terminal['terminal']=='capacity' and len(set(ends))==len(ends)==28 and all(t==1 for _,t in ends) and len({x//N for x,_ in ends})==1,'28 distinct points on one plane')
            out.append({'prefix':prefix,'required':None,'retained':[],'terminal':terminal['terminal'],'steps':len(terminal['steps']),'sha256':hashlib.sha256(b).hexdigest()})
            continue
        seen=set(r['remaining']);demand(len(seen)==len(r['remaining']),'repeated remaining')
        groups=Counter()
        for row,reason in r['structural']:
            demand(row not in seen,'duplicate evidence');seen.add(row);h=bank[mark,row]
            if reason=='negative':
                ok=any((banned[(d*N+t)//8]>>((d*N+t)%8))&1 for d,t in h.items())
            elif reason=='signed':ok=any(d in D and D[d]!=t for d,t in h.items())
            elif reason=='vector':ok=any(not meets(table,h) for table in hosts)
            elif reason=='cap':
                sh={d for d,t in itertools.chain(D.items(),h.items()) if t==0}
                ok=any(rep(plus(a,b)) in sh or unsigned(a,b) in sh for a,b in itertools.combinations(sh,2))
            else:raise ValueError(reason)
            demand(ok,'invalid structural rejection');groups[reason]+=1
        for row,x,y,z in r['physical']:
            demand(row not in seen,'duplicate physical rejection');seen.add(row)
            demand(len({x,y,z})==3 and x//N==y//N==z//N,'compulsory line endpoints')
            demand(proved(x,1) and proved(y,1) and proved(z,2),'missing conditional incidences')
            demand(bank[mark,row].get(unsigned(x%N,y%N))==plus(plus(x%N,y%N),z%N),'candidate line total')
            groups['physical']+=1
        demand(seen==domains[mark] and len(seen)==r['native_original'],'original domain coverage')
        out.append({'prefix':prefix,'required':mark,'original':len(seen),'retained':r['remaining'],'reasons':dict(groups),'prerequisite_steps':len(r['prerequisite_steps']),'sha256':hashlib.sha256(b).hexdigest()})
    result={'fixed':'7:1352','records':out,'fully_excluded':[v['prefix'] for v in out if not v['retained']]}
    q.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({'proved':len(out),'excluded':result['fully_excluded'],'smallest_frontiers':sorted((len(v['retained']),v['prefix'],v['required']) for v in out)[:10]}))
if __name__=='__main__': main()

