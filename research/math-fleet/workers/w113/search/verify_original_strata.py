"""Check the physical root signs, packed-leaf arities, and every binary join in an original C00 stratum."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import tarfile

A=(-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1)
B=(-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1)
specs={2:((1,)*13,tuple(-i for i in A)),4:((1,)*13,A,tuple(-i for i in B))}
def sha(data):return hashlib.sha256(data).hexdigest()

def verify(archive,number):
    rows=specs[number];ns=f'W113Vega13.C00Subtree{number}';safe=re.compile(r'\b(?:sorry|admit|axiom|unsafe|implemented_by)\b')
    with tarfile.open(archive,mode='r|xz') as tar:
        files={}
        for item in tar:
            assert item.isfile() and item.name not in files and '/' not in item.name
            files[item.name]=tar.extractfile(item).read()
    m=json.loads(files.pop('manifest.json'))
    assert m['namespace']==ns and set(files)==set(m['file_sha256'])
    assert all(sha(b)==m['file_sha256'][name] for name,b in files.items())
    def read(name):
        s=files[name+'.lean'].decode();assert not safe.search(s);return s
    root=read(m['context']);assert root.startswith('import H1Bridge\n')
    assert re.findall(r'^def domain0 := roots (\d+) (\w+)$',root,re.M)==[('0','true')]
    stages=re.findall(r'^def stage(\d+) : Linear 13 := !\[([^\]]+)\]$',root,re.M)
    assert [(int(i),tuple(map(int,v.split(',')))) for i,v in stages]==list(enumerate(rows,1))
    gates=re.findall(r'^def domain(\d+) := AffineClosure\.(positive|negative) domain(\d+) stage(\d+)$',root,re.M)
    assert gates==[(str(i),'positive',str(i-1),str(i)) for i in range(1,len(rows)+1)]
    assert re.findall(r'^def t0 := (\w+)$',root,re.M)==[f'domain{len(rows)}']
    true_forms={};children={};tree={0}
    for line in root.splitlines():
        if a:=re.fullmatch(r'def l(\d+) : Linear 13 := !\[([^\]]+)\]',line):
            p=int(a[1]);row=tuple(map(int,a[2].split(',')));assert p in tree and p not in children and len(row)==13 and set(row)=={-1,1}
            true_forms[p]=row;children[p]={}
        if a:=re.fullmatch(r'def t(\d+) := AffineClosure\.(positive|negative) t(\d+) l(\d+)',line):
            c,sign,p=int(a[1]),a[2],int(a[3]);assert int(a[4])==p and p in children and c not in tree and sign not in children[p]
            children[p][sign]=c;tree.add(c)
    assert all(set(x)=={'positive','negative'} for x in children.values())
    leaves={};printed=[]
    for name,meta in m['modules'].items():
        src=read(name);assert re.findall(r'^import (\w+)$',src,re.M)==[m['context']]
        ids=[]
        for h in re.finditer(r'^namespace '+re.escape(ns)+r'\.N(\d+)\n(.*?)^end '+re.escape(ns)+r'\.N\1$',src,re.M|re.S):
            i=int(h[1]);body=h[2];assert i in tree and i not in children and i not in leaves
            assert re.search(fr'^theorem conclusion : AffineWireTree.Solves t{i} goal := by$',body,re.M)
            q=re.search(r'^def p : Fin (\d+) → CachedRows.Data := !\[(.*)\]$',body,re.M)
            assert q and int(q[1])>0 and int(q[1])==len(re.findall(r'⟨[^⟩]*⟩',q[2]))
            assert all(re.search(r'^theorem '+t+r' : [^\n]+ := by decide \+kernel$',body,re.M) for t in ('pos','caps','bound','energy'))
            leaves[i]=int(q[1]);ids.append(i)
        assert ids==meta['leaves'];printed.extend(ids)
    final=read(m['entry']);assert re.findall(r'^import (\w+)$',final,re.M)==list(m['modules'])
    assert 'ChildRouter.SolvesCell' not in final and re.search(r'^#print axioms '+re.escape(ns)+r'\.solve0$',final,re.M)
    proved=set()
    for line in final.splitlines():
        if not line.startswith('theorem solve'):continue
        q=re.fullmatch(r'theorem solve(\d+) : AffineWireTree.Solves t\1 goal := (.*)',line);assert q,line
        i=int(q[1]);assert i not in proved
        if i in leaves:assert q[2]==f'N{i}.conclusion'
        else:
            c=children[i];a,b=c['positive'],c['negative'];assert {a,b}<=proved
            assert q[2]==f'AffineWireTree.combine t{i} l{i} goal solve{a} solve{b}'
        proved.add(i)
    assert proved==tree and set(leaves)==tree-set(children) and len(children)+1==len(leaves)==m['leaves']
    return {'region':number,'target':ns+'.solve0','modules':m['leaf_modules'],'leaves':len(leaves),
            'signed_physical_joins':len(children),'policies':sum(leaves.values()),'leaf_arity_range':[min(leaves.values()),max(leaves.values())],
            'fixed_domain_signed_rows':rows,'source_sha256':m['original_sha256'],'archive_sha256':sha(archive.read_bytes())}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('region',type=int,choices=tuple(specs));ap.add_argument('archive',type=Path)
    a=ap.parse_args();print(json.dumps(verify(a.archive,a.region),indent=2))
