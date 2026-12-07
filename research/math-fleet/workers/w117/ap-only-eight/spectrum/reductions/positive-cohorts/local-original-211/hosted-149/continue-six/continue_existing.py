"""Continue the single unopened child of six authenticated W02 historical source proofs."""
import gzip
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def make_formula(out):
    r=[[-a,-(a+d),-(a+2*d)] for d in range(1,139) for a in range(1,279-2*d)]
    r.extend([[a+k*d for k in range(17)] for d in range(1,18) for a in range(1,279-16*d)])
    r.extend([[-(279-2*d),-(279-d)] for d in range(1,140)]);r.extend([[-278],[-277],list(range(262,277))])
    out.write_text('p cnf 278 21602\n'+''.join(' '.join(map(str,c))+' 0\n' for c in r));assert digest(out)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729';return r
def strict(rows,g,h):
    s=set(g)
    for k,i in enumerate(h):
        c=rows[i-1];assert not any(x in s for x in c)
        v=[x for x in c if -x not in s]
        if k+1==len(h):assert not v
        else:assert len(v)==1;s.add(v[0])
def main():
    kernel,roster,catalog,zipfile_path,out,lane=sys.argv[1:];kernel,roster,catalog,zipfile_path,out=map(Path,[kernel,roster,catalog,zipfile_path,out])
    out.mkdir(parents=True,exist_ok=True);work=out.parent;work.mkdir(parents=True,exist_ok=True)
    lane=int(lane);expected=json.loads(catalog.read_text())['lanes'][str(lane)]
    assert zipfile_path.stat().st_size==expected['provider']['bytes'] and digest(zipfile_path)==expected['provider']['digest'].split(':')[1]
    assert digest(roster)=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
    gs=json.loads(roster.read_text());form=work/'original.cnf';rows=make_formula(form)
    subprocess.run(['cc','-O3','-mpopcnt','-std=c11',str(kernel/'resume.c'),'-o',str(work/'resume')],check=True)
    subprocess.run(['c++','-O3','-std=c++17',str(kernel/'audit.cpp'),'-o',str(work/'audit')],check=True)
    def audit(g,path):
        a=json.loads(subprocess.check_output([str(work/'audit'),str(form),str(path),*map(str,g)]));assert a['nodes']*2==path.stat().st_size
        return a
    def pack(src,dest):
        with src.open('rb') as f,dest.open('wb') as fout,gzip.GzipFile(filename='',mode='wb',fileobj=fout,compresslevel=3,mtime=0) as z:shutil.copyfileobj(f,z)
    empty=work/'empty.u16';empty.write_bytes(b'')
    with zipfile.ZipFile(zipfile_path) as outer:
        for target in expected['cases']:
            i=target['id'];g=gs[i];e=out/str(i);e.mkdir(exist_ok=True)
            members=[n for n in outer.namelist() if n.split('/')[-1]==str(i)+'.partial.zip'];assert len(members)==1
            old=outer.read(members[0]);assert len(old)==target['bytes'] and hashlib.sha256(old).hexdigest()==target['sha256']
            fresh=[];kept=[]
            with zipfile.ZipFile(io.BytesIO(old)) as z:
                p=json.loads(z.read('summary.json'));assert p['id']==i and p['guard']==g and not p['complete'] and p['source_sha256']==digest(form)
                order=p['order'];assert len(order)==len(p['children'])==target['total_children'] and all(x in rows[p['source_row']-1] for x in order)
                gs2=[g+[-v for v in order[:j]]+[x] for j,x in enumerate(order)]
                strict(rows+[[-v for v in s] for s in gs2],g,p['join'])
                for k,c in enumerate(p['children']):
                    pick=order[k];seed=gs2[k];assert c['pick']==pick and c['seed']==seed
                    if c['status']!='source_replayed':
                        fresh.append((pick,seed));continue
                    name=str(pick)+'.u16.gz';body=z.read(name);assert hashlib.sha256(body).hexdigest()==c['gzip_sha256']
                    raw=work/'foreign.u16';raw.write_bytes(gzip.decompress(body));assert digest(raw)==c['raw_sha256']
                    a=audit(seed,raw);assert not a.pop('open') and a['nodes']==c['replay']['nodes']
                    kept.append({'pick':pick,'nodes':a['nodes'],'raw_sha256':c['raw_sha256'],'prior_gzip':c['gzip_sha256']});raw.unlink()
            assert len(fresh)==1 and len(kept)==target['verified_children']
            pick,seed=fresh[0];prefix=empty;timeline=[]
            for n,limit in enumerate([3500000,8500000,22000000]):
                dst=work/('retained-'+str(i)+'-'+str(n)+'.u16')
                result=subprocess.run([str(work/'resume'),str(form),str(prefix),str(dst),str(limit),*map(str,seed)],capture_output=True,text=True)
                assert result.returncode in [0,20],(result.returncode,result.stdout,result.stderr)
                with prefix.open('rb') as prev,dst.open('rb') as nxt:
                    for b in iter(lambda:prev.read(1<<20),b''):assert b==nxt.read(len(b))
                timeline.append({'added_budget':limit,'prior_sha256':digest(prefix),'current_sha256':digest(dst),'stdout':result.stdout,'exit':result.returncode})
                if prefix!=empty:prefix.unlink()
                prefix=dst
                if result.returncode==20:break
            a=audit(seed,prefix);closed=not a['open'];assert closed==(result.returncode==20)
            raw_sha=digest(prefix);packed=e/('missing-'+str(pick)+'.u16.gz');pack(prefix,packed);prefix.unlink()
            r={'canonical_id':i,'canonical_guard':g,'previous_source_run':47711249187,'previous_source_lane':lane,'previous_source_artifact':expected['provider'],'verified_prior_member':target,'source_row':p['source_row'],'positive_join':p['join'],'case_order':order,'kept_verified':kept,'fresh':{'pick':pick,'guard':seed,'history':timeline,'original_replay':a,'raw_sha256':raw_sha,'gzip_sha256':digest(packed),'gzip_bytes':packed.stat().st_size},'original_source_complete':closed,'entire_H4':False}
            (e/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
            print('W117_CONTINUED',json.dumps({'id':i,'kept':len(kept),'previous_words':sum(x['nodes'] for x in kept),'fresh_pick':pick,'fresh_original_words':a['nodes'],'complete':closed,'open_suffixes':len(a['open']),'raw_sha256':raw_sha,'receipt_sha256':digest(e/'receipt.json')}),flush=True)
if __name__=='__main__':main()
