"""Recover three previously closed original N3 cones from one immutable pair of search partitions."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib, io, json, lzma, subprocess, sys, tarfile, tempfile
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
import compile_hosted_cell as wire
import endpoint_frontier as ep
HEAD='4310b16085d3bf24f42a7070b99a09ca88f50c7b'
SOURCE='6d89342a15ecf31079f1bddc5b3c8584bcb619775082f546b9cccfd5e9b75dab'
BLOBS=['2c356fcd9ae52a0d1f2186db191639ed9aff89ea','e3595cd8be0c20f1bce83b70b5da67285ebd8e09','85e1c417544aeabecd5827be6bb32ae1b5bdd394','0cf795c2599caeec40a116bd9ea028f00260cb80']
PROVED={'110111011100011':(64,688),'110111011100010':(64,686),'110111010001111':(42,524)}
N3=ep.RESULTS.parent/'endpoint-cone-results/C00/node3.json.xz'
def compact(x):return json.dumps(x,separators=(',',':'))
def digest(s):return hashlib.sha256(s).hexdigest()
def fetch(path):
    oid=subprocess.check_output(['git','rev-parse',HEAD+':'+str(path)]).decode().strip()
    b=subprocess.check_output(['git','cat-file','blob',oid])
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==oid
    return oid,b
def guard(n,side):
    r=wire.form(n);return r if side=='1' else tuple(-z for z in r)
def context(tree,base,path):
    return base+tuple(guard(tree[path[:i]],s) for i,s in enumerate(path))
def canonical(raw):
    base=tuple(map(tuple,wire.getbase(0)));assert raw[:43]==base and raw[45]==(1,)*13
    c=list(base)
    for v in ((1,)*13,)+raw[43:45]+raw[46:]:
        if v not in c[38:]:c.append(v)
    ix=tuple(i if i<43 else c.index(r,38) for i,r in enumerate(raw));assert all(c[i]==v for i,v in zip(ix,raw))
    return tuple(c),ix
def implication(rows,target):
    if target in rows:return [[rows.index(target),'1']]
    a=np.array(rows,dtype=int);z=linprog(np.ones(len(rows)),A_eq=a.T,b_eq=target,bounds=(0,None),method='highs-ds',options={'presolve':False})
    if not z.success:return None
    out=[[i,str(Fraction(float(x)).limit_denominator(10**6))] for i,x in enumerate(z.x) if x>1e-10]
    if any(sum(Fraction(q)*rows[i][j] for i,q in out)!=num for j,num in enumerate(target)):return None
    return out
def expand(d,mp):
    acc=defaultdict(Fraction)
    for i,v in d:
        for j,w in mp[i]:acc[j]+=Fraction(v)*Fraction(w)
    return [[j,str(v)] for j,v in sorted(acc.items()) if v]
def translate(n,mp,rows):
    canonical_rows,projection=canonical(rows)
    if n['kind']=='empty':
        d=expand(n['dual'],mp);wire.checked_projection(d,projection,canonical_rows,(-1,)*13);return {'kind':'empty','dual':d}
    pol=[[a,b,w,expand(lo,mp),expand(hi,mp)] for a,b,w,lo,hi in n['policies']]
    prod=defaultdict(Fraction);extras=[]
    for term in n['terms']:
        if isinstance(term[0],str):extras.append(term);continue
        i,j,q=term
        for k,x in mp[i]:
            for h,y in mp[j]:prod[tuple(sorted((k,h)))]+=Fraction(q)*Fraction(x)*Fraction(y)
    out={'kind':'endpoint_mixture','policies':pol,'terms':extras+[[a,b,str(v)] for (a,b),v in sorted(prod.items()) if v]}
    wire.aff(out,tuple(rows),tuple(range(len(rows))));wire.aff(out,canonical_rows,projection);return out
def recover_all(output):
    oid,raw=fetch(N3);assert digest(raw)==SOURCE and oid=='a776f73dfedae1c7949095853fe53c3b923290ce'
    original=json.loads(lzma.decompress(raw));del raw
    with tempfile.TemporaryDirectory() as d:
        w=Path(d);ep.load_inputs(w);base=ep.read_base(w,0)
        from verify_endpoints import check
        allnodes=dict(base['nodes']);pending=[]
        for k,want in enumerate(BLOBS):
            got,raw=fetch(ep.state_file(0,k));assert got==want
            diff=json.loads(lzma.decompress(raw));ep.validate_partition(base,diff,k)
            assert allnodes.keys().isdisjoint(diff['nodes']);allnodes.update(diff['nodes']);pending+=diff['pending']
        ambient=tuple(map(tuple,base['base']));opens=Counter()
        for p in pending:
            for i in range(len(p)+1):opens[p[:i]]+=1
        output.mkdir(parents=True,exist_ok=True);members={};receipt={}
        bundle=output/'n3-grafts-4310b160-000.tar.xz'
        with tarfile.open(bundle,'w:xz',preset=3) as tar:
            for k,counts in sorted(PROVED.items()):
                assert k in original['pending'];rows=context(original['nodes'],tuple(map(tuple,original['base'])),k)
                out={};sour={};proofs=[];stats=Counter()
                def walk(path,rel,rows,mp):
                    n=allnodes[path]
                    if n['kind']=='split':
                        for s in sorted(('1','0'),key=lambda s:opens[path+s]):
                            r=guard(n,s);implied=implication(rows,r)
                            if implied:
                                proofs.append([path,s,implied]);return walk(path+s,rel,rows,mp+[implied])
                        v=guard(n,'1');out[rel]={'kind':'split','mask':sum(1<<j for j,x in enumerate(v) if x==1)}
                        for s in ['1','0']:walk(path+s,rel+s,rows+(guard(n,s),),mp+[[[len(rows),'1']]])
                    else:
                        assert n['kind'] in ('empty','endpoint_mixture')
                        new=translate(n,mp,rows);out[rel]=new;sour[rel]=path
                        if n['kind']=='endpoint_mixture':stats['endpoints']+=1;stats['policies']+=len(n['policies'])
                walk('','',rows,[[[i,'1']] for i in range(len(ambient))])
                assert (stats['endpoints'],stats['policies'])==counts
                g={'schema':'w113-open-N3-whole-cone-graft-v1','target_path':k,'base':rows,'cell':0,'nodes':out,'pending':[],'source_paths':sour,'eliminated_splits':proofs,'counts':dict(stats),'broad_commit':HEAD,'shard_blobs':dict(enumerate(BLOBS))}
                b=compact(g).encode();f=w/'independent-graft.json';f.write_bytes(b);v=check(f,list(map(list,rows)))
                assert v['whole_cell'] and v['coefficient_equalities']==91*counts[0] and v['exact_endpoint_policies']==counts[1]
                ent=tarfile.TarInfo(k+'.json');ent.size=len(b);ent.mode=0o644;tar.addfile(ent,io.BytesIO(b))
                members[k]={'sha256':digest(b),'endpoint_leaves':counts[0],'policies':counts[1],'quadratic_coefficients':91*counts[0]}
                receipt[k]={i:v[i] for i in ('whole_cell','open_leaves','closed_leaves','exact_endpoint_policies','coefficient_equalities')}
                print(k,receipt[k],flush=True)
        reference={'schema':1,'target_snapshot':HEAD,'target_sha256':SOURCE,'bundles':[{'path':bundle.name,'sha256':wire.digest(bundle),'members':members}]}
        (output/'n3-graft-registry.json').write_text(json.dumps(reference,indent=2)+'\n')
        (output/'n3-graft-recovery-receipt.json').write_text(json.dumps({'snapshot':HEAD,'source_blob':oid,'delta_blobs':BLOBS,'independent_fraction_replay':receipt},indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);recover_all(p.parse_args().output)
