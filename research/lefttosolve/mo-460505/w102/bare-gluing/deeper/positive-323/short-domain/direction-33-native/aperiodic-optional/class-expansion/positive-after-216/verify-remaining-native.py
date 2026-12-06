#!/usr/bin/env python3
"""Verify specimen 323 primary 1664 traces in seven ternary coordinates."""
from pathlib import Path
import hashlib,json,sys
def load(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def tern(x):return tuple((x//3**i)%3 for i in range(7))
def enc(x):return sum((a%3)*3**i for i,a in enumerate(x))
def axis(x,y):return min(enc([a-b for a,b in zip(tern(x),tern(y))]),enc([b-a for a,b in zip(tern(x),tern(y))]))
def summ(x,y,z):return enc([sum(q) for q in zip(tern(x),tern(y),tern(z))])
def verify(study,folder,packet):
    source=load(study/'../../fixed-host-quotient.json');cat=source['catalogue'];bare={1:0}
    for i,j,k in cat['specification']:
        line=[3*sum(a*3**r for r,a in enumerate(reversed(cat['rows'][z])))+(cat['phases'][z]+b)%3 for z,b in ((i,0),(j,0),(k,1))]
        for x,y in ((0,1),(0,2),(1,2)):assert bare.setdefault(axis(line[x],line[y]),summ(*line))==summ(*line)
    assert len(bare)==109
    p=load(packet);flags=(folder/'flags.bin').read_bytes();raw=(folder/'bank.txt').read_bytes()
    assert sha(flags)==p['primary_flags_sha256']=='c06ebab5b21691604ac12110697693e876b67596c67990f0c520d927144f2264'
    assert sha(raw)==p['native_bank_sha256']=='e705f7c22666efeeac7206b2f4feff599155d1bfdf6568dd04ce38060facd050'
    rows={}
    for line in raw.decode().splitlines():
        s,n,*pairs=map(int,line.split());rows[s,n]=list(zip(pairs[::2],pairs[1::2]))
    assert len(rows)==22238
    secondary=load(study/'../../primary-1664-native-35.json')['cases'];seen=set();n=0;hist={}
    for r in p['records']:
        k=r['original'];path=tuple(map(tuple,r['path']));assert (k,path) not in seen;seen.add((k,path))
        child=secondary[k];assert child['unconditioned_row']==[19,r['secondary_native']]
        fixed=dict(bare);assert list(map(tuple,r['table']))==rows[path[-1]]
        for d,t in source['primary_tables'][1]+child['cells']+[dt for idx in path for dt in rows[idx]]:
            assert fixed.setdefault(d,t)==t
        f=r['fragment'];assert 0<=f<3481;flags_f=flags[f*2187:(f+1)*2187]
        assert r['seed']==[x for x,h in enumerate(flags_f) if h==1]
        points=set(r['seed'])
        for x,y,d,t,z in r['steps']:
            assert x!=y and x in points and y in points and z not in points
            assert axis(x,y)==d and summ(x,y,z)==fixed[d]==t
            points.add(z);n+=1
        kind=r['kind'];hist[kind]=hist.get(kind,0)+1
        if kind=='exterior':assert r['terminal']==[z] and flags_f[z]==2
        else:assert kind=='capacity' and len(r['terminal'])==len(set(r['terminal']))==len(points)>=28 and set(r['terminal'])==points
    assert len(seen)==390 and n==5492 and hist=={'exterior':307,'capacity':83}
    assert len(p['unresolved'])==219 and all((k,tuple(map(tuple,w))) not in seen for k,_,w in p['unresolved'])
    return {'cases':len(seen),'physical_joins':n,'terminal':hist,'native_bank_sha256':sha(raw),'primary_flags_sha256':sha(flags),'archive_sha256':sha(packet.read_bytes())}
if __name__=='__main__': print(json.dumps(verify(*map(Path,sys.argv[1:])),separators=(',',':')))
