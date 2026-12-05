"""Overlay verified original N3 grafts on currently open descendants, preserving every established node."""
import argparse, hashlib, json, lzma, re, shutil, sys, tarfile, tempfile
from collections import Counter
from pathlib import Path
import compile_hosted_cell as wire
ANCHOR='4310b16085d3bf24f42a7070b99a09ca88f50c7b'
FROZEN='6d89342a15ecf31079f1bddc5b3c8584bcb619775082f546b9cccfd5e9b75dab'
PRIOR='ed5ddd47a1abdefb8fc8e0f79b4b714c158bb6a3101c0e89b47396ad815cd6b0'
def enc(x):return json.dumps(x,separators=(',',':')).encode()
def blob(p):
    h=hashlib.sha1(b'blob '+str(p.stat().st_size).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def guard(n,s):
    r=wire.form(n);assert len(r)==13 and set(r)=={-1,1};return r if s=='1' else tuple(-z for z in r)
def ctx(j,base,p):return base+tuple(guard(j.splits[p[:i]],s) for i,s in enumerate(p))
def canonical(rows):
    base=tuple(map(tuple,wire.getbase(0)));assert rows[:43]==base and rows[45]==(1,)*13
    dest=list(base)
    for v in ((1,)*13,)+rows[43:45]+rows[46:]:
        if v not in dest[38:]:dest.append(v)
    ix=tuple(i if i<43 else dest.index(r,38) for i,r in enumerate(rows));assert all(dest[i]==r for i,r in zip(ix,rows))
    return tuple(dest),ix
def audit_shape(nodes,frontier):
    pending=set(frontier);assert len(pending)==len(frontier) and set(nodes.offsets).isdisjoint(pending)
    todo=[''];seen=set();opened=set()
    while todo:
        p=todo.pop()
        if p in pending:opened.add(p);continue
        assert p in nodes.offsets and p not in seen;seen.add(p)
        if p in nodes.splits:todo.extend((p+'0',p+'1'))
    assert seen==set(nodes.offsets) and opened==pending
def overlay(g,prefix,target,rows,emit,count):
    source=tuple(map(tuple,g['base']));assert rows[:len(source)]==source and len(source)==46+len(prefix)
    def walk(rel,p,srows,trows,m):
        n=g['nodes'][rel]
        if n['kind']=='split':
            v=guard(n,'1');neg=tuple(-x for x in v)
            if v in trows[38:]:s='1';r=v
            elif neg in trows[38:]:s='0';r=neg
            else:
                emit(p,{'kind':'split','mask':sum(1<<i for i,x in enumerate(v) if x==1)})
                for s,r in (('0',neg),('1',v)):walk(rel+s,p+s,srows+(r,),trows+(r,),m+(len(trows),))
                return
            count['elided']+=1;walk(rel+s,p,srows+(r,),trows,m+(trows.index(r,38),));return
        assert len(m)==len(srows) and all(trows[j]==r for j,r in zip(m,srows))
        c,ix=canonical(trows)
        def shift(d):return [[m[j],v] for j,v in d]
        if n['kind']=='empty':
            d=shift(n['dual']);wire.checked_projection(d,ix,c,(-1,)*13);node={'kind':'empty','dual':d};count['empty']+=1
        else:
            assert n['kind']=='endpoint_mixture'
            terms=[]
            for t in n['terms']:
                if isinstance(t[0],str):assert t[0] in ('square','density');terms.append(t)
                else:
                    i,j,w=t;u,v=sorted((m[i],m[j]));terms.append([u,v,w])
            node={'kind':'endpoint_mixture','policies':[[a,b,w,shift(lo),shift(hi)] for a,b,w,lo,hi in n['policies']],'terms':terms}
            wire.aff(node,c,ix);count['endpoints']+=1;count['policies']+=len(node['policies'])
        emit(p,node)
    walk('',target,source,rows,tuple(range(len(source))))
def apply(source,registry,output,receipt,source_sha256=None,temporary=None):
    if sys.flags.optimize:raise ValueError('exact verification requires Python assertions enabled')
    source=source.resolve();registry=registry.resolve();output=output.resolve();receipt=receipt.resolve()
    if registry.is_dir():registry=registry/'n3-graft-registry.json'
    assert len({source,output,receipt})==3
    digest=wire.digest(source);assert source_sha256 is None or source_sha256==digest
    m=json.loads(registry.read_bytes());assert m['schema']==1 and m['target_snapshot']==ANCHOR and m['target_sha256']==FROZEN
    owners={}
    for b in m['bundles']:
        assert Path(b['path']).name==b['path']
        for p in b['members']:
            assert re.fullmatch('[01]+',p) and p not in owners;owners[p]=b['path']
    assert all(not any(p[:i] in owners for i in range(1,len(p))) for p in owners)
    with tempfile.TemporaryDirectory(dir=temporary,prefix='n3-overlay-') as scratch:
        w=Path(scratch);raw=w/'source.json';newfile=w/'new.json';xz=w/'out.json.xz'
        with lzma.open(source,'rb') as f,raw.open('wb') as a:shutil.copyfileobj(f,a)
        j=wire.IndexedNodes(raw);old=j.metadata;base=tuple(map(tuple,old['base']))
        assert old['cell']==0 and old['node']==3 and old['prior_sha256']==PRIOR
        canonical(base);audit_shape(j,old['pending'])
        match={p:[] for p in owners};pending=[]
        for q in old['pending']:
            p=next((q[:i] for i in range(1,len(q)+1) if q[:i] in owners),None)
            if p is None:pending.append(q)
            else:match[p].append(q)
        added=set();c=Counter();applied={};spool=w/'append.jsonl'
        with spool.open('wb') as out:
            def emit(p,n):
                assert p not in j.offsets and p not in added;added.add(p);out.write(enc([p,n])+b'\n')
            for b in m['bundles']:
                archive=registry.parent/b['path'];assert wire.digest(archive)==b['sha256']
                with tarfile.open(archive,'r:xz') as t:
                    assert t.getnames()==[p+'.json' for p in b['members']]
                    for p,meta in b['members'].items():
                        info=t.getmember(p+'.json');assert info.isfile();data=t.extractfile(info).read()
                        assert hashlib.sha256(data).hexdigest()==meta['sha256']
                        if not match[p]:continue
                        g=json.loads(data);assert g['schema']=='w113-open-N3-whole-cone-graft-v1' and g['target_path']==p and g['cell']==0 and not g['pending']
                        assert ctx(j,base,p)==tuple(map(tuple,g['base']))
                        for q in match[p]:overlay(g,p,q,ctx(j,base,q),emit,c)
                        applied[p]=match[p]
        if added:
            header={k:v for k,v in old.items() if k not in ('nodes','pending','retries')};opens=set(pending)
            with newfile.open('wb') as out:
                out.write(enc(header)[:-1]+b',"nodes":{');first=True
                def write_item(p,data):
                    nonlocal first
                    if not first:out.write(b',')
                    first=False;out.write(enc(p)+b':'+data)
                for p,(a,b) in j.offsets.items():write_item(p,j.data[a:b])
                with spool.open('rb') as f:
                    for line in f:
                        p,n=json.loads(line);write_item(p,enc(n))
                out.write(b'},"pending":'+enc(pending)+b',"retries":'+enc({k:v for k,v in old.get('retries',{}).items() if k in opens})+b'}\n')
            n=wire.IndexedNodes(newfile);audit_shape(n,pending);assert len(n)==len(j)+len(added)
            for p,(a,b) in j.offsets.items():
                u,v=n.offsets[p];assert j.data[a:b]==n.data[u:v]
            n.close()
            with newfile.open('rb') as f,lzma.open(xz,'wb',preset=2) as out:shutil.copyfileobj(f,out)
        else:shutil.copyfile(source,xz)
        report={'schema':1,'source_sha256':digest,'source_blob':blob(source),'registry_sha256':wire.digest(registry),'snapshot':ANCHOR,'source_nodes_preserved_verbatim':len(j),'source_open':len(old['pending']),'output_open':len(pending),'pending':len(pending),'covered_open_descendants':sum(map(len,applied.values())),'applied_prefixes':applied,'generated_nodes':len(added),'verified_output_leaves':c['endpoints'],'verified_empty_leaves':c['empty'],'verified_policies':c['policies'],'verified_pivot_capacities':2*c['policies'],'verified_quadratic_coefficients':91*c['endpoints'],'already_present_split_guards_eliminated':c['elided'],'node3_sha256':wire.digest(xz),'node3_blob':blob(xz)}
        assert report['source_open']-report['covered_open_descendants']==len(pending)
        j.close()
        for final,fromfile in ((output,xz),(receipt,w/'receipt.json')):
            final.parent.mkdir(parents=True,exist_ok=True)
            if final==receipt:fromfile.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
            with tempfile.NamedTemporaryFile(dir=final.parent,delete=False) as tmp,fromfile.open('rb') as f:
                shutil.copyfileobj(f,tmp);fn=Path(tmp.name)
            fn.replace(final)
    print(json.dumps({k:v for k,v in report.items() if k!='applied_prefixes'}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ('source','registry','output','receipt'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--source-sha256');p.add_argument('--temporary',type=Path);apply(**vars(p.parse_args()))
