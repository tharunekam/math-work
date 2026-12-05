"""Enumerate the necessary vector host of an extra signed line in one host pair."""
from array import array
from argparse import ArgumentParser
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import base64,hashlib,json,zlib

N,F=2187,3481
@lru_cache(None)
def smalladd(x,y):return (x+y)%3+3*smalladd(x//3,y//3) if x or y else 0
def add(x,y):return smalladd(x%81,y%81)+81*smalladd(x//81,y//81)
neg=[add(x,x)for x in range(N)]
def sub(x,y):return add(x,neg[y])
def rep(x):return min(x,neg[x])
def decode(z):return zlib.decompress(base64.b64decode(z))
def plane(basis):
    u,v,w=basis
    return [add(x,add(y,z)) for z in [0,w,neg[w]] for y in [0,v,neg[v]] for x in [0,u,neg[u]]]
def line(a,b):return frozenset((rep(a),rep(b),rep(add(a,b)),rep(sub(a,b))))

def main():
    p=ArgumentParser()
    for key in ('row','geometry45','prepared','short_domain','flags','templates','output'):p.add_argument(key,type=Path)
    p.add_argument('--axis',type=int,required=True);p.add_argument('--total',type=int,required=True)
    a=p.parse_args();r=json.loads(a.row.read_bytes());k=r['case']['prior'];h,s=a.axis,a.total
    assert r['verified'] and [h,s] in r['required_lines'] and s!=0 and h==rep(h)
    flags=a.flags.read_bytes();assert hashlib.sha256(flags).hexdigest()==r['physical_sha256']
    bank=a.templates.read_bytes();assert hashlib.sha256(bank).hexdigest()=='e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4'
    geom=a.geometry45.read_bytes();assert hashlib.sha256(geom).hexdigest()=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323'
    T=array('h');T.frombytes(geom[:2*N])
    local=[i for i in range(1,27)if i==rep(i)]
    templates=[(i,list(bank[13*i:13*i+13]))for i in range(3744)if bank[13*i]==3]
    assert len(templates)==108
    original=json.loads((a.short_domain/'signed1834-saturated-affine-horn.json').read_bytes())
    horn=next(m for m in original['models'] if m['template']==k)['mask']
    mm=decode(horn['z']);assert hashlib.sha256(mm).hexdigest()==horn['sha']
    full=json.loads((a.short_domain/f'signed1834-{k}-full-45-mask.json').read_bytes());old=decode(full['bitmask_zlib_base64'])
    assert hashlib.sha256(old).hexdigest()==full['bitmask_sha256']
    masks=bytes(x|y for x,y in zip(old,mm))
    knownshort=set();knownlines=set();hosts=[]
    for roots in ([list(map(int,l.split()))for l in (a.prepared/f'first-{k}.tsv').read_text().splitlines()],r['case']['table']):
        hosts.append({d for d,t in roots})
        for d,t in roots:assert T[d] in (-1,t);T[d]=T[neg[d]]=t
    for d,t in r['required_lines']:
        for axis in {d,rep(add(d,t)),rep(sub(d,t))}:
            assert T[axis] in (-1,t);T[axis]=T[neg[axis]]=t
    for d,t in enumerate(T):
        if d and d==rep(d) and t>=0:
            if t==0:knownshort.add(d)
            else:knownlines.add(line(d,t))
    for L in knownlines:assert len(L)==4
    mandatory=[[y for y,b in enumerate(flags[f*N:(f+1)*N])if b==1]for f in range(F)]
    pairs=defaultdict(list)
    for f,P in enumerate(mandatory):
        for x,y in combinations(P,2):pairs[rep(sub(x,y))].append((f,add(x,y)))
    U=set(plane((h,s,0)));assert len(U)==9
    used=set(U);records=[];counts=Counter();nspaces=0
    for w in range(1,N):
        if w in used:continue
        pts=plane((h,s,w));outside=set(pts)-U;assert len(outside)==18 and used.isdisjoint(outside);used.update(outside)
        nspaces+=1;ax=[rep(pts[i]) for i in local];axes=set(ax);assert len(axes)==13
        counts['compatible_leading_signed_line']+=len(templates)
        if any(len(axes&H) not in (0,1,13) for H in hosts):continue
        if any(L&axes and not L<=axes for L in knownlines):continue
        # Four compulsory points of a nonvector plane in one coset would
        # contradict plane intersection. Three in one coset must make a line.
        cosets={};required={};impossible=False
        for i in range(N):
            if i in cosets:continue
            for x in pts:cosets[add(x,i)]=i
        for P in mandatory:
            groups=defaultdict(list)
            for x in P:groups[cosets[x]].append(x)
            for B in groups.values():
                if len(B)>=4:impossible=True;break
                if len(B)==3:
                    x,y,z=B;v=add(x,add(y,z))
                    for u in (rep(sub(x,y)),rep(sub(y,z)),rep(sub(z,x))):
                        if u in required and required[u]!=v:impossible=True;break
                        required[u]=v
                if impossible:break
            if impossible:break
        if impossible:continue
        counts['passing_space_incidence']+=len(templates)
        allow=[]
        for d in ax:
            ok=[]
            for t in pts:
                index=N*d+t
                ok.append(T[d] in (-1,t) and required.get(d,t)==t and not masks[index//8]&(1<<(index%8)) and all(flags[f*N+sub(t,xy)]!=2 for f,xy in pairs[d]))
            allow.append(ok)
        good=[]
        for j,table in templates:
            if not all(allow[i][v]for i,v in enumerate(table)):continue
            shorts=knownshort|{ax[i] for i,v in enumerate(table) if v==0}
            if any(rep(add(x,y))in shorts or rep(sub(x,y))in shorts for x,y in combinations(shorts,2)):continue
            good.append(j)
        if good:records.append({'basis':[h,s,w],'templates':good})
    assert len(used)==N and nspaces==121 and counts['compatible_leading_signed_line']==13068
    out=dict(signed_row=r['row'],two_host_case=r['case'],forced_new_line=[h,s],
             flags_sha256=r['physical_sha256'],counts=counts,possible_3spaces=len(records),
             possible_3rd_templates=sum(len(z['templates'])for z in records),survivors=records)
    a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(out['possible_3spaces'],out['possible_3rd_templates'])
if __name__=='__main__':main()
