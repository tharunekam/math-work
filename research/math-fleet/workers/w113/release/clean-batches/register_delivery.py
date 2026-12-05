"""Rebuild later W113 source packets from the original signed Git objects and native checker ZIPs."""
import argparse
from collections import Counter, defaultdict
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import tempfile
import time
from urllib.parse import urlencode
import zipfile
import clean_batch as c
import batch_plan

WORKER=c.WORKER
DELIVERY=WORKER+'/delivery/'
REGISTRATIONS=WORKER+'/release/clean-batches/registrations/'
BRANCH='research/math-fleet/w113'
PROOF='05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c'
UPSTREAM='cf897bde0934deb069a1b2205766a03c07f71a5c'
ROOT='Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1'
TARGET='W113Vega13.pentagonLightVega13'
TYPE='OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1'
ALLOWED={'propext','Classical.choice','Quot.sound'}
UPPER={'H1Cells':'9229dadbf72b523e5277574b3dcd4db5da4a46342c0dd7efd35fd5ed845aea86',
'H1CellAdditions':'6f706dc6cddcdc2abb7fb5e897334a1e7f82fefc8db5218df4abf2ba69f5905f',
'H1Cell12':'587c3fa9c75752e3dc56bb0ca38b242a9d783c1c3289b3319c8493d1a28cbb3a',
'H1Assembly':'dba23055cde9f2dbea822ee5e44d293a0e767b12ee94a4f08d8a9a93fa006a25',
'H1After04':'562523223861af605b901f778c4d4c862858273be1e250c66191760769404fff',
'H1After08':'99c82fefa3ec84763972e690dd09d5d07d81c363f7a69199025732ea36d31b7f',
'H1Complete':'507a36f30da30dc93fff895500446d872bb05817e42c4aa68b3f7867a3b7e8c3'}
REGIONS={'0':'40f04251c39dbb46dd39094dd7149817dbe5c2533c3c5381b82d919db3cb8df1',
'4':'620625a2bcace1ecfb9f549e3f7a403c4697c79e9162db63e4277c3eb45847de',
'8':'4717b1a5eb7964e0094b8f28a51dfdd6a8ee05d968f4d7030620173cf25625fe'}
need=c.need

def encode(data):
    return (json.dumps(data,indent=2,ensure_ascii=False)+'\n').encode()

def filehash(path):
    with Path(path).open('rb') as source:
        return hashlib.file_digest(source,'sha256').hexdigest()

class RegisteredFiles:
    def __init__(self,repo,commit,prefix,scratch):
        self.repo=repo;self.prefix=prefix;self.work=Path(scratch)
        need(c.SHA.fullmatch(commit) and c.git(repo,'rev-parse',commit+'^{commit}').decode().strip()==commit,'unexpected source revision')
        self.blobs={};self.paths={};self.digests={}
        for row in c.git(repo,'ls-tree','-r','-z',commit,'--',prefix.rstrip('/')).split(b'\0'):
            if not row:continue
            metadata,raw=row.split(b'\t',1);mode,typ,oid=metadata.split();name=raw.decode()
            need(mode==b'100644' and typ==b'blob' and name.startswith(prefix),'nonregular input')
            self.blobs[name[len(prefix):]]=oid.decode()
    def copy_blob(self,key,dest):
        oid=self.blobs[key];size=int(c.git(self.repo,'cat-file','-s',oid))
        blob=hashlib.sha1(f'blob {size}\0'.encode());digest=hashlib.sha256();count=0
        with subprocess.Popen(['git','-C',str(self.repo),'cat-file','blob',oid],stdout=subprocess.PIPE) as proc:
            while chunk:=proc.stdout.read(1<<20):
                dest.write(chunk);blob.update(chunk);digest.update(chunk);count+=len(chunk)
            need(proc.wait()==0 and count==size and blob.hexdigest()==oid,'different Git blob: '+key)
        return count,digest.hexdigest()
    def get(self,rel):
        p=PurePosixPath(rel)
        need(rel and str(p)==rel and not p.is_absolute() and '..' not in p.parts and '\\' not in rel,'unsafe relative source')
        if rel in self.paths:return self.paths[rel]
        direct=rel in self.blobs;parts=rel+'.parts.json' in self.blobs
        need(direct!=parts,'missing or ambiguous logical source '+rel)
        pieces={k for k in self.blobs if re.fullmatch(re.escape(rel)+r'\.part[0-9]{3,}',k)}
        path=self.work/rel;path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('wb') as target:
            if direct:
                need(not pieces,'surplus parts for '+rel)
                _,digest=self.copy_blob(rel,target)
            else:
                raw=io.BytesIO();self.copy_blob(rel+'.parts.json',raw);m=json.loads(raw.getvalue())
                need(m['reassemble']=='concatenate parts in order' and m['path']==self.prefix+rel and m['parts'],'unbound part descriptor')
                keys=[rel+f'.part{i:03}' for i in range(len(m['parts']))]
                need(pieces==set(keys),'missing or surplus retained part')
                for key,row in zip(keys,m['parts']):
                    need(row['path']==self.prefix+key,'reordered or foreign part')
                    n,h=self.copy_blob(key,target)
                    need(n==row['bytes'] and n>0 and h==row['sha256'],'tampered part '+key)
                target.flush();digest=filehash(path)
                need(path.stat().st_size==m['bytes'] and digest==m['sha256'],'tampered logical source '+rel)
        self.paths[rel]=path;self.digests[rel]=digest
        return path

def table(m,plan,files):
    paths=[p for batch in plan for p in batch['paths']]
    need(len(paths)==len(files)==len(set(paths))==654 and Counter(p.split('/')[0] for p in paths)=={'proofs':437,'reductions':217},'incomplete 654-file inventory')
    need(m['official_files']==files and set(m['tested_paths'])==set(files),'delivery lacks official positive files')
    need(len(plan)==11 and plan==batch_plan.make_plan(files,[],ROOT),'batch order differs from immutable plan')

def positive_h1(m,report,raw,aid):
    h=m['full_H1']
    need(m['run']>0 and c.SHA.fullmatch(m['worker_commit']) and c.SHA.fullmatch(m['upstream_base']),'unbound delivery run')
    need(h==report and m['target']==ROOT and h['verified'] is True and h['target']==TARGET and h['type']==TYPE and
         m['proof_commit']==PROOF==h['proof_commit'] and h['formal']==c.FORMAL and h['mathlib']==c.MATHLIB and h['regime_upstream']==UPSTREAM and set(h['axioms'])<=ALLOWED,'incorrect registered H1')
    need(set(h['modules'])==set(UPPER) and set(h['regions'])==set(REGIONS),'incomplete native H1')
    for name,expected in UPPER.items():
        row=h['modules'][name]
        need(row['source_sha256']==expected and row['exit']==0 and c.SHA256.fullmatch(row['olean_sha256']),'incorrect upper module '+name)
    for region,expected in REGIONS.items():
        row=h['regions'][region];run={'0':m['run'],'4':47504628742,'8':47499932264}[region]
        need(row['run']==run and row['proof_source_sha256']==expected and row['target']==f'W113Vega13.C{int(region):02}.solved' and
             c.SHA256.fullmatch(row['verified_files'][f'H1Cell{int(region):02}.olean']) and set(row['axioms'])<=ALLOWED,'incorrect region '+region)
    need(raw.stat().st_size==aid['bytes'] and 'sha256:'+filehash(raw)==aid['sha256'],'tampered native H1 ZIP')
    with zipfile.ZipFile(raw) as z:
        need(z.testzip() is None and len(z.namelist())==len(set(z.namelist())) and json.loads(z.read('full-H1-verdict.json'))==h,'native archive differs')
        log=z.read('H1Complete.log').decode();match=re.search(re.escape(TARGET)+r"'? depends on axioms:\s*\[([^\]]*)\]",log)
        if match:axes=sorted(x.strip() for x in match[1].split(',') if x.strip())
        else:need(re.search(re.escape(TARGET)+r"'? does not depend on any axioms",log),'missing kernel axiom trace');axes=[]
        need(axes==sorted(h['axioms']),'different kernel axioms')
    return {'target':TARGET,'type':TYPE,'proof_commit':PROOF,'axioms':axes,'archive_id':aid['id'],'zip_sha256':aid['sha256']}

def original_row(path,source,z,record):
    h=c.digest(source);need(h==record['sha256'],'different source '+path)
    multi='targets.txt' in z.namelist();pre=Path(path).stem+'/' if multi else ''
    names=z.read('targets.txt' if multi else 'target.txt').decode().splitlines()
    need(path in names and len(names)==len(set(names)) and (multi or names==[path]),'wrong original target')
    need(json.loads(z.read('manifest.json'))[path]==h,'different native-source manifest')
    read=lambda n:z.read(pre+n).decode().strip()
    version=z.read('versions.txt').decode().splitlines()
    need(len(version)>=3 and c.SHA.fullmatch(version[0].strip()) and version[1].strip()==c.FORMAL and version[2].startswith('Lean (version 4.33.1,'),'incorrect native versions')
    if pre+'source.sha256' in z.namelist():need(read('source.sha256').split()==[h,path],'native source digest mismatch')
    else:need(any(line.split()==[h,path] for line in version),'missing raw source hash')
    command=read('command.txt').split()
    expected=record['command'].split() if isinstance(record['command'],str) else record['command']
    need(command==expected and len(command)==4 and command[:3]==['bash','tools/check.sh',path] and command[-1].endswith('verdict.json'),'unexpected native command')
    lint=json.loads(read('lint.json'));v=json.loads(read('verdict.json'));typ='step' if path.startswith('proofs/') else 'reduction'
    need(read('exit-code.txt')=='0' and lint.get('ok') is True and lint['file']==v['file']==path and v['verdict']=='accepted' and
         v['type']==typ and v.get('ok',True) is True and not v.get('errors') and (typ!='step' or v.get('polarity','proof')=='proof'),'nonpositive native verdict '+path)
    return {'source_sha256':h,'source_git_blob':c.git_blob(source),'source_bytes':len(source),'artifact_id':record['zip_id'],'receipt_member':pre+'verdict.json',
            'checker_exit':0,'static_lint':True,'verdict':'accepted','type':'proof' if typ=='step' else typ}

def packet(part,files,rows,sources,archives,checker,out):
    name=part['id'];paths=part['paths'];out.mkdir(parents=True,exist_ok=True)
    selected={p:rows[p] for p in paths};items={}
    for p in paths:
        aid=str(selected[p]['artifact_id']);items[aid]=archives[aid][0]
    ix={'registered_plan_commit':c.PLAN,'batch':part,'checker_base':checker,'formal_conjectures':c.FORMAL,'source_files':selected,'original_artifacts':items}
    archive=out/(name+'.tar.xz')
    def add(t,n,src):
        entry=tarfile.TarInfo(n);entry.mode=0o644
        if isinstance(src,bytes):entry.size=len(src);t.addfile(entry,io.BytesIO(src))
        else:
            entry.size=src.stat().st_size
            with src.open('rb') as f:t.addfile(entry,f)
    with tarfile.open(archive,'w:xz',preset=6) as tar:
        add(tar,'index.json',encode(ix))
        for p in paths:add(tar,'sources/'+p,sources[p])
        for aid,row in sorted(items.items()):add(tar,row['path'],archives[aid][1])
    raw=archive.read_bytes()
    ix['packet']={'archive':archive.name,'bytes':len(raw),'sha256':c.digest(raw),'git_blob':c.git_blob(raw),'member_count':1+len(selected)+len(items)}
    path=out/(name+'-index.json');path.write_bytes(encode(ix))
    c.registration({'part':name,'index_sha256':filehash(path),'packet_sha256':c.digest(raw)},part,files,path)
    return {'index':path.name,'index_sha256':filehash(path),**ix['packet']}

def api(path):
    return json.loads(subprocess.check_output(['gh','api','repos/tharunekam/math-work/'+path]))

def online_records(m,needed):
    runs={m['run'],*[x['run'] for x in m['tested_paths'].values()]};found={}
    for rid in sorted(runs):
        run=api('actions/runs/'+str(rid))
        if rid==m['run']:need(run['head_sha']==m['worker_commit'] and run['head_branch']==BRANCH,'different aggregate run')
        page=1
        while True:
            arts=api(f'actions/runs/{rid}/artifacts?per_page=100&page={page}')['artifacts']
            for a in arts:
                if a['id'] in needed:
                    need(a['workflow_run']['id']==rid and a['workflow_run']['head_sha']==run['head_sha'],'different artifact producer')
                    found[a['id']]=a
            if len(arts)<100:break
            page+=1
    need(set(found)==needed,'original artifact metadata missing: '+str(sorted(needed-set(found))))
    return found

def receipt_map(files,m,sources,store,metadata):
    grouped=defaultdict(list);rows={};archives={}
    for p,wanted in files.items():
        row=m['tested_paths'][p];need(row['sha256']==wanted,'different tested source');grouped[row['zip_id']].append(p)
    for aid,targets in grouped.items():
        q=store.get('receipt-zips/'+str(aid)+'.zip');a=metadata[aid];digest=filehash(q)
        need(q.stat().st_size==a['size_in_bytes'] and 'sha256:'+digest==a['digest'],'original ZIP differs: '+str(aid))
        archives[str(aid)]=({'path':f'original-zips/{aid}.zip','sha256':digest,'bytes':q.stat().st_size,'name':a['name'],
                             'github_run':a['workflow_run']['id'],'workflow_head':a['workflow_run']['head_sha']},q)
        with zipfile.ZipFile(q) as z:
            need(len(set(z.namelist()))==len(z.namelist()) and z.testzip() is None,'damaged or duplicate ZIP members')
            for p in targets:
                row=m['tested_paths'][p]
                need(row['run']==a['workflow_run']['id'] and row['zip_sha256']==a['digest'],'wrong retained original')
                rows[p]=original_row(p,sources[p].read_bytes(),z,row)
    return rows,archives

def verify_wrappers(m,files,metadata,store):
    """Verify the outer lane and each nested original when the final lane deferred a target."""
    found={}
    for reg in m['current_checker_zips']:
        if 'targets' not in reg:continue
        aid=reg['id'];targets=reg['targets']
        wrapped={p:m['tested_paths'][p] for p in targets if m['tested_paths'][p]['zip_id']!=aid}
        if not wrapped:continue
        art=metadata[aid]
        src=store.get('receipt-zips/'+str(aid)+'.zip')
        need(art['workflow_run']['id']==m['run'] and art['digest']==reg['sha256']=='sha256:'+filehash(src) and
             src.stat().st_size==reg['bytes']==art['size_in_bytes'],'unbound aggregate lane')
        with zipfile.ZipFile(src) as z:
            need(len(z.namelist())==len(set(z.namelist())) and z.testzip() is None and
                 z.read('targets.txt').decode().splitlines()==targets and json.loads(z.read('manifest.json'))=={p:files[p] for p in targets},
                 'different aggregate file inventory')
            prior=json.loads(z.read('prior-official.json'))
            need(set(prior)==set(wrapped),'different deferred originals in aggregate')
            ids={}
            for p,row in wrapped.items():
                r=prior[p];old=r['original_archive'];k=row['zip_id']
                need(r['zip_id']==k==old['id'] and r['run']==row['run']==old['run'] and
                     r['sha256']==row['sha256']==files[p] and r['zip_sha256']==row['zip_sha256']==old['sha256']==metadata[k]['digest'],
                     'incorrect deferred source '+p)
                ids[k]=old
            nested={n for n in z.namelist() if n.startswith('original-receipts/') and n.endswith('.zip')}
            need(nested=={f'original-receipts/{k}.zip' for k in ids},'unreferenced nested original')
            for k,old in ids.items():
                name=f'original-receipts/{k}.zip';info=z.getinfo(name)
                need(info.file_size==old['bytes']==metadata[k]['size_in_bytes'],'nested ZIP length mismatch')
                with z.open(info) as f:need('sha256:'+hashlib.file_digest(f,'sha256').hexdigest()==old['sha256'],'nested ZIP checksum mismatch')
        found[str(aid)]={'targets':len(targets),'deferred':len(wrapped),'original_ids':sorted(ids),'sha256':reg['sha256']}
    return found

def sources_from_delivery(store,m,files):
    archive=store.get('upstream-files.tar.xz')
    need(filehash(archive)==m['source_archive_sha256'],'altered whole source archive')
    sources={};total=0
    with tarfile.open(archive,'r|xz') as tf:
        for item in tf:
            p=item.name
            need(item.isfile() and p in files and p not in sources and 0<item.size<=512*1024,'unexpected or duplicate delivered source '+p)
            source=store.get('upstream-files/'+p);data=tf.extractfile(item)
            need(source.stat().st_size==item.size and hashlib.file_digest(data,'sha256').hexdigest()==files[p]==filehash(source),
                 'logical source and source archive disagree '+p)
            sources[p]=source;total+=item.size
    need(set(sources)==set(files),'source archive is incomplete')
    return sources,total

def authored_plan(repo):
    base=WORKER+'/release/final/full-plan/'
    files=json.loads(c.git_object(repo,c.PLAN,base+'files.json'))
    plan=json.loads(c.git_object(repo,c.PLAN,base+'batches.json'))
    return files,plan

def build(repo,commit,out):
    files,plan=authored_plan(repo);out=Path(out);out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        store=RegisteredFiles(repo,commit,DELIVERY,tmp)
        m=json.loads(store.get('verified-manifest.json').read_bytes());table(m,plan,files)
        base=m['upstream_base']
        natives=[r for r in m['current_checker_zips'] if r.get('kernel_target')==TARGET]
        need(len(natives)==1,'missing or ambiguous native H1 producer')
        a=natives[0];needed={r['zip_id'] for r in m['tested_paths'].values()}|{r['id'] for r in m['current_checker_zips']}
        meta=online_records(m,needed)
        need(meta[a['id']]['workflow_run']['id']==m['run'] and meta[a['id']]['workflow_run']['head_sha']==m['worker_commit'] and
             meta[a['id']]['name']=='w113-h1-integrated-'+m['worker_commit'] and meta[a['id']]['digest']==a['sha256'] and
             meta[a['id']]['size_in_bytes']==a['bytes'],'wrong native aggregate artifact')
        full=positive_h1(m,json.loads(store.get('full-H1-verdict.json').read_bytes()),store.get('receipt-zips/native-full-H1-'+str(a['id'])+'.zip'),a)
        sources,size=sources_from_delivery(store,m,files)
        wrapping=verify_wrappers(m,files,meta,store)
        rows,archives=receipt_map(files,m,sources,store,meta)
        # Generate titles and upstream-compatible filename tables using the corrected registered layout.
        public=out/'public';public.mkdir(exist_ok=True)
        batch_plan.write_packets(public,plan,ROOT,m['run'],base,m['tested_paths'])
        outputs={}
        for part in plan[2:]:
            dest=out/part['id'];result=packet(part,files,rows,sources,archives,base,dest)
            for filename in ('PR-title.txt','PR-body.md'):
                shutil.copyfile(public/'batches'/part['id']/filename,dest/filename)
            content=(dest/'PR-body.md').read_text()
            lines=re.findall(r'^\| \x60([^\x60]+)\x60 \| \x60([0-9a-f]{64})\x60 \|$',content,re.M)
            need(lines==[(p,files[p]) for p in part['paths']] and len(content)<=65536,'missing upstream filename table '+part['id'])
            result['body_sha256']=filehash(dest/'PR-body.md');result['required_paths']=part['requires_paths'];outputs[part['id']]=result
        shutil.rmtree(public)
        need(set(outputs)=={f'part-{i:03}' for i in range(3,12)},'incorrect registration parts')
        c.dump(out/'registration.json',{'delivery_commit':commit,'manifest_sha256':store.digests['verified-manifest.json'],
            'plan_commit':c.PLAN,'producer_run':m['run'],'producer_head':m['worker_commit'],'original_checker_base':base,
            'proof_commit':PROOF,'full_H1':full,'all_original_files':len(rows),'source_bytes':size,
            'source_archive_sha256':m['source_archive_sha256'],'all_positive_original_zips':len(archives),
            'original_archive_artifacts':{str(i):{'run':r['workflow_run']['id'],'head':r['workflow_run']['head_sha'],
                'name':r['name'],'digest':r['digest'],'bytes':r['size_in_bytes']} for i,r in sorted(meta.items())},
            'originals_recovered_from_aggregate_lanes':wrapping,'parts':outputs,'fork_requests_created':0})
    return outputs

def publish(repo,delivery,folder):
    # A single scoped fast-forward commit makes all nine registrations visible together.
    prefix=REGISTRATIONS+delivery+'/'
    paths={prefix+str(p.relative_to(folder)):p for p in folder.rglob('*') if p.is_file()}
    need(paths and all(p.startswith(prefix) for p in paths),'empty or out-of-scope registration')
    staged={}
    for path,local in paths.items():
        need(local.stat().st_size<100*1024*1024,'registration packet exceeds canonical Git blob limit')
        staged[path]=c.git(repo,'hash-object','-w',str(local.resolve())).decode().strip()
    for attempt in range(12):
        c.git(repo,'fetch','--quiet','--depth=1','--filter=blob:none','origin','refs/heads/'+BRANCH)
        head=c.git(repo,'rev-parse','FETCH_HEAD').decode().strip()
        prior=c.git(repo,'ls-tree','-r','-z',head,'--',prefix.rstrip('/')).split(b'\0')
        existing={row.split(b'\t')[1].decode():row.split(b'\t')[0].split()[2].decode() for row in prior if row}
        if existing:
            need(existing==staged,'conflicting registered output already exists for this delivery')
            return head
        with tempfile.TemporaryDirectory() as tmp:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(tmp)/'index'),GIT_AUTHOR_NAME='github-actions[bot]',GIT_COMMITTER_NAME='github-actions[bot]',
                     GIT_AUTHOR_EMAIL='41898282+github-actions[bot]@users.noreply.github.com',GIT_COMMITTER_EMAIL='41898282+github-actions[bot]@users.noreply.github.com')
            git=lambda args,**kw:subprocess.check_output(['git','-C',str(repo),*args],env=env,**kw)
            git(['read-tree',head]);raw=b''.join(f'100644 {oid}\t{p}\n'.encode() for p,oid in sorted(staged.items()))
            git(['update-index','--index-info'],input=raw)
            tree=git(['write-tree']).decode().strip()
            cs=git(['commit-tree',tree,'-p',head],input=b'Register parts 003 through 011 from the exact closed W113 H1 delivery\n').decode().strip()
            changed=set(c.git(repo,'diff','--name-only',head,cs).decode().splitlines())
            need(changed==set(staged),'registration commit has unrelated changes')
            pushed=subprocess.run(['git','-C',str(repo),'push','--quiet','origin',cs+':refs/heads/'+BRANCH],capture_output=True)
            if pushed.returncode==0:
                need(c.git(repo,'show',cs+':'+prefix+'registration.json')==paths[prefix+'registration.json'].read_bytes(),'registry readback mismatch')
                return cs
        time.sleep(min(15,attempt+1))
    raise ValueError('work branch moved during registration; artifacts remain available')

def find_delivery():
    head=api('git/ref/heads/'+BRANCH)['object']['sha']
    seen=[]
    for name in ('verified-manifest.json','verified-manifest.json.parts.json'):
        path=DELIVERY+name
        history=api('commits?'+urlencode({'sha':head,'path':path,'per_page':1}))
        if history:seen.append((path,history[0]['sha']))
    if not seen:return None
    tree=api('git/trees/'+head+'?recursive=1')
    need(not tree['truncated'],'incomplete branch inventory')
    actual={x['path'] for x in tree['tree']}
    candidates=[sha for path,sha in seen if path in actual]
    if not candidates:return None
    need(len(candidates)==1 and c.SHA.fullmatch(candidates[0]),'ambiguous delivery registration')
    registration=REGISTRATIONS+candidates[0]+'/registration.json'
    return candidates[0], registration in actual

def main():
    p=argparse.ArgumentParser(description=__doc__);cmd=p.add_subparsers(dest='cmd',required=True)
    monitor=cmd.add_parser('watch');monitor.add_argument('--minutes',type=int,default=120)
    build_cli=cmd.add_parser('build');build_cli.add_argument('repo',type=Path);build_cli.add_argument('delivery');build_cli.add_argument('out',type=Path)
    push_cli=cmd.add_parser('publish');push_cli.add_argument('repo',type=Path);push_cli.add_argument('delivery');push_cli.add_argument('out',type=Path)
    args=p.parse_args()
    if args.cmd=='watch':
        deadline=time.monotonic()+args.minutes*60
        while True:
            try:found=find_delivery()
            except subprocess.CalledProcessError as e:
                if time.monotonic()>=deadline:raise
                found=None;print('Transient registry lookup:',e,flush=True)
            commit,done=found if found else ('',False)
            state='registered' if done else 'ready' if commit else 'waiting'
            c.dump('delivery-observer.json',{'state':state,'delivery_commit':commit,'checked_at':datetime.now(timezone.utc).isoformat()})
            if found or time.monotonic()>=deadline:
                c.output('state',state);c.output('delivery',commit);return
            time.sleep(max(1,min(180,deadline-time.monotonic())))
    elif args.cmd=='build':
        need(c.SHA.fullmatch(args.delivery),'invalid delivery SHA')
        for rev in (args.delivery,c.PLAN):
            c.git(args.repo,'fetch','--quiet','--no-tags','--depth=1','--filter=blob:none','origin',rev)
        build(args.repo,args.delivery,args.out)
    else:
        need(json.loads((args.out/'registration.json').read_bytes())['delivery_commit']==args.delivery,'registration and source differ')
        cs=publish(args.repo,args.delivery,args.out)
        c.dump('registration-commit.json',{'commit':cs,'delivery':args.delivery,'root':REGISTRATIONS+args.delivery})
if __name__=='__main__':main()
