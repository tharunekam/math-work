"""Reconstruct the C00 successor union from one immutable Git tree in bounded memory.

Every original and successor owns an explicit ordered set of path roots. Only
nodes reachable below exactly those roots enter the normalized proof. Missing
worker files keep all of their roots open. The normalization uses canonical
sorted-key JSON, matching the original hosted verifier byte for byte.
"""
import argparse,hashlib,json,lzma,os,shutil,subprocess,sys,tarfile,tempfile
from pathlib import Path
from compile_hosted_cell import IndexedNodes, digest, getbase, form

SCOPE='research/math-fleet/workers/w113/search/'
FROZEN='6d3ad8b9628951a53b00999cd7714c4299ee3cd04bcba820a48c0607be7b8036'
RUN=47492099404;JOBS=(145586928522,145586928466,145586928533,145586928484)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def object_sha(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def inventory(idx,roots):
    meta=idx.metadata;pending=meta['pending'];assert len(pending)==len(set(pending)) and len(roots)==len(set(roots));seen=set();open_paths=set();stack=list(roots)
    while stack:
        p=stack.pop()
        if p not in idx.offsets:
            assert p not in open_paths;open_paths.add(p);continue
        assert p not in seen;seen.add(p)
        if p in idx.splits:
            m=idx.splits[p]['mask'];assert type(m) is int and 0<m<8191;stack.extend((p+'0',p+'1'))
    assert len(seen)==len(idx) and open_paths==set(pending),'lost, foreign, or unreachable proof paths'
    assert all(p in open_paths and type(n) is int and n>0 for p,n in meta.get('retries',{}).items())

def normalized(base,lookup,pending,out):
    tmp=out.with_suffix('.partial');out.parent.mkdir(parents=True,exist_ok=True)
    with tmp.open('wb') as w:
        w.write(b'{"base":'+canon(base)+b',"cell":0,"nodes":{')
        for i,p in enumerate(sorted(lookup)):
            if i:w.write(b',')
            w.write(canon(p)+b':'+canon(lookup[p][p]))
        w.write(b'},"pending":'+canon(pending)+b'}')
    tmp.replace(out)

def run(repo,commit,out,work=None):
    if sys.flags.optimize:raise RuntimeError('exact check requires enabled assertions')
    def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
    head=git('rev-parse','--verify',commit+'^{commit}').decode().strip();records={}
    for row in git('ls-tree','-r',head,'--',SCOPE.rstrip('/')).decode().splitlines():
        meta,path=row.split('\t');records[path.removeprefix(SCOPE)]=meta.split()[2]
    def at(name):
        oid=records[name];raw=git('cat-file','blob',oid);assert object_sha(raw)==oid;return raw
    manifest_raw=at('endpoint-c00-transfer.json');manifest=json.loads(manifest_raw);transfer=sha(manifest_raw)
    assert manifest['schema']==1 and manifest['kind']=='quiescent-c00' and manifest['source_attempt']>=1 and manifest['source_run']==RUN and manifest['parts_per_shard']==6 and manifest['frozen_sha256']==FROZEN and len(manifest['producers'])==4
    sources=[];children=[];pending=[];lookup={};opened=[]
    with tempfile.TemporaryDirectory(dir=work) as td:
        temp=Path(td);archive=temp/'frozen.tar.xz';archive.write_bytes(at('endpoint-base-065437.tar.xz'));assert digest(archive)==FROZEN
        with tarfile.open(archive) as t:
            raw=t.extractfile('endpoints-cell00.json').read();hashes=json.load(t.extractfile('manifest.json'))['inputs'];assert sha(raw)==hashes['endpoints-cell00.json'];(temp/'base.json').write_bytes(raw)
        frozen=IndexedNodes(temp/'base.json');opened.append(frozen);assert frozen.metadata['cell']==0 and frozen.metadata['base']==getbase(0);inventory(frozen,['']);base=frozen.metadata['base'];fr=frozen.metadata['pending']
        def collect(idx):
            assert lookup.keys().isdisjoint(idx.offsets),'duplicate node ownership';lookup.update((p,idx) for p in idx)
        def read(raw,name):
            f=temp/(name+'.json')
            with lzma.open(__import__('io').BytesIO(raw),'rb') as z,f.open('wb') as w:shutil.copyfileobj(z,w)
            h=IndexedNodes(f);opened.append(h);return h
        collect(frozen)
        for old,r in enumerate(manifest['producers']):
            assert r['shard']==old and r['job_id']==JOBS[old] and r['job_status']=='completed' and r['job_conclusion']=='success' and r['completed_at'] and r['artifact_id']>0 and len(r['artifact_sha256'])==64
            name=r['source_path'];assert name in (f'endpoint-results/cell00-shard{old}.json.xz',f"endpoint-c00-seeds/producer{old}-{r['source_sha256']}.json.xz")
            raw=at(name);assert object_sha(raw)==r['source_blob'] and sha(raw)==r['source_sha256'];oldmap=read(raw,'producer'+str(old));o=oldmap.metadata;oroot=fr[old::4];assert o['schema']==1 and o['archive']==FROZEN and o['cell']==0 and o['shard']==old and o['roots_sha256']==sha(canon(oroot));inventory(oldmap,oroot);collect(oldmap);q=o['pending'];assert len(q)==r['open_leaves'] and len(oldmap)==r['nodes'] and sha(canon(q))==r['ordered_pending_sha256'];sources.append({'shard':old,'blob':r['source_blob'],'sha256':r['source_sha256'],'open':len(q),'nodes':len(oldmap)})
            for part in range(6):
                roots=q[part::6];name=f'endpoint-c00-successor-results/from{old}-part{part}.json.xz';record={'old':old,'part':part,'initial_roots':len(roots),'roots_sha256':sha(canon(roots))}
                if name not in records:pending.extend(roots);children.append(dict(record,present=False,open=len(roots)));continue
                raw=at(name);idx=read(raw,f'{old}-{part}');s=idx.metadata;assert s['schema']==1 and (s['old'],s['part'])==(old,part) and s['transfer_sha256']==transfer and s['roots_sha256']==record['roots_sha256'];inventory(idx,roots);collect(idx);pending.extend(s['pending']);children.append(dict(record,present=True,open=len(s['pending']),nodes=len(idx),sha256=sha(raw),blob=records[name]))
        assert len(set(pending))==len(pending)
        stack=[''];seen=set();missing=set();mixtures=closed=policies=empty=dense=0
        while stack:
            p=stack.pop();index=lookup.get(p)
            if index is None:assert p not in missing;missing.add(p);continue
            assert p not in seen;seen.add(p)
            if p in index.splits:stack.extend((p+'0',p+'1'));continue
            n=index[p];closed+=1
            if n['kind']=='empty':empty+=1
            else:assert n['kind']=='endpoint_mixture';mixtures+=1;policies+=len(n['policies']);dense+=sum(t[0]=='density' for t in n['terms'])
        assert len(seen)==len(lookup) and missing==set(pending) and closed+len(missing)==1+len([k for k in seen if k in lookup[k].splits])
        normalized(base,lookup,pending,out)
        for h in opened:h.close()
        receipt={'schema':'w113-c00-independent-successor-union-v1','branch_head':head,'transfer_sha256':transfer,'frozen_archive_sha256':FROZEN,'source_run':RUN,'cell':0,'packet_sha256':digest(out),'whole_cell':not pending,'open_leaves':len(pending),'closed_leaves':closed,'policies':policies,'endpoint_leaves':mixtures,'empty_leaves':empty,'positive_density_terms':dense,'status':'authenticated structure; arithmetic is checked separately by the endpoint verifier and lowerer','producers':sources,'successors':children};out.with_suffix('.structural-receipt.json').write_bytes(json.dumps(receipt,indent=2).encode()+b'\n');print(head,len(lookup),closed,len(pending),receipt['packet_sha256'],flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('repository',type=Path);ap.add_argument('commit');ap.add_argument('output',type=Path);ap.add_argument('--scratch',type=Path);a=ap.parse_args();run(a.repository,a.commit,a.output,a.scratch)
