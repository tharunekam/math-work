"""Prepare one verified fork batch and its original Lean receipts for the CLI publisher."""
import argparse
import base64
import errno
import filecmp
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import quote, urlencode
import tempfile
from types import SimpleNamespace
import zipfile

import clean_batch as cb
from archive_clean_packet import persist

ACCOUNT = 'tharunekam/math-work'
ARCHIVE = 'verification/oma-publication'

def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2)+'\n').encode()

def gh_json(path):
    proc = subprocess.run(['gh','api',path],check=True,capture_output=True,timeout=120)
    return json.loads(proc.stdout)

def archive_identity(run, artifact_id, request, blob, obj, execution):
    cb.need(execution['id']==run and execution['repository']['full_name']==ACCOUNT and
            obj['workflow_run']['head_sha']==execution['head_sha'] and cb.SHA.fullmatch(execution['head_sha']),
            'archive and workflow execution provenance disagree')
    expected='w113-clean-'+request['part']+'-'+request['fork_commit']+'-verified'
    cb.need(obj['id']==artifact_id and obj['workflow_run']['id']==run and obj['name']==expected,
            'artifact does not belong to the requested clean fork run')
    cb.need(not obj['expired'] and obj['size_in_bytes']==len(blob) and
            obj['digest']=='sha256:'+hash_bytes(blob),'different original GitHub ZIP')
    cb.need(execution.get('head_branch')=='research/math-fleet/w113','unexpected workflow source branch')
    return {'id':artifact_id,'sha256':hash_bytes(blob),'run':run,
            'workflow_head':obj['workflow_run']['head_sha'],'bytes':len(blob),'name':expected}

def verified_job(run, identity):
    result=subprocess.run(['gh','api','--paginate','--slurp',
        f'repos/{ACCOUNT}/actions/runs/{run}/jobs?filter=latest&per_page=100'],
        check=True,capture_output=True,timeout=120)
    jobs=[j for page in json.loads(result.stdout) for j in page['jobs']]
    aggregate=[j for j in jobs if j['head_sha']==identity['workflow_head'] and j['conclusion']=='success'
        and any(step['name']=='Authenticate every original verdict and prove full coverage' and
                step['conclusion']=='success' for step in j['steps'])]
    cb.need(aggregate,'no successful original aggregate checker job')
    return sorted(j['id'] for j in aggregate)

def install_packet(out, destination):
    try:
        out.rename(destination)
        return
    except OSError as exc:
        if exc.errno not in (errno.EEXIST,errno.ENOTEMPTY):raise
    def paths(tree):
        return {p.relative_to(tree) for p in tree.rglob('*') if p.is_file()}
    names=paths(out)
    cb.need(destination.is_dir() and paths(destination)==names and
            all(filecmp.cmp(out/p,destination/p,shallow=False) for p in names),
            'different existing release at the destination')

def immutable_file(revision, path):
    cb.need(cb.SHA.fullmatch(revision),'unpinned evidence revision')
    locator=f'repos/{ACCOUNT}/contents/'+quote(path,safe='/')+'?ref='+revision
    return subprocess.run(['gh','api','-H','Accept: application/vnd.github.raw+json',locator],
                          check=True,capture_output=True,timeout=240).stdout

def original_inputs(request, directory, read=immutable_file):
    plan_root=cb.WORKER+'/release/final/full-plan/'
    batches=json.loads(read(cb.PLAN,plan_root+'batches.json'))
    files=json.loads(read(cb.PLAN,plan_root+'files.json'))
    matches=[b for b in batches if b['id']==request['part']]
    cb.need(len(matches)==1 and matches[0]['branch']==request['branch'],'unknown planned fork')
    batch=matches[0]
    cb.need(0<len(batch['paths'])<=200 and len(set(batch['paths']))==len(batch['paths']) and
            all(cb.PATH.fullmatch(p) and cb.SHA256.fullmatch(files[p]) for p in batch['paths']),
            'invalid immutable plan or target')
    reg=request['registration_commit'];remote=request['registration_index']
    index=directory/'original-index.json'
    index.write_bytes(read(reg,remote))
    packed_name=request['part']+'.tar.xz'
    packet=directory/packed_name
    packet.write_bytes(read(reg,str(Path(remote).with_name(packed_name))))
    return batch,files,cb.registration(request,batch,files,index),index,packet

def gh_write(path, method, document):
    proc=subprocess.run(['gh','api','-X',method,path,'--input','-'],input=json_bytes(document),
                        check=True,capture_output=True,timeout=180)
    return json.loads(proc.stdout)

def mirror_tree(root, prefix, sources, query):
    cache={}
    def children(oid):
        if oid not in cache:
            result=query('repos/'+ACCOUNT+'/git/trees/'+oid)
            cb.need(result['sha']==oid and not result['truncated'],'incomplete worker source tree')
            cache[oid]={entry['path']:entry for entry in result['tree']}
        return cache[oid]
    oid=root
    for component in prefix.split('/'):
        entry=children(oid).get(component)
        if entry is None:return {}
        cb.need(entry['type']=='tree','invalid worker source directory')
        oid=entry['sha']
    locations=children(oid)
    selected={}
    for target,expected in sources.items():
        sector,name=target.split('/')
        if sector not in locations:continue
        cb.need(locations[sector]['type']=='tree','unexpected source directory')
        entry=children(locations[sector]['sha']).get(name)
        if entry is None:continue
        cb.need(entry['type']=='blob' and entry['mode']=='100644' and entry['sha']==expected['git_blob'],
                'worker mirror differs from the published fork: '+target)
        selected[target]=entry['sha']
    return selected

def preserve_mirror(request, sources, fetch_source):
    branch='research/math-fleet/w113'
    prefix=cb.WORKER+'/release/clean-batches/published-forks/'+request['fork_commit']+'/sources'
    base='repos/'+ACCOUNT+'/git/'
    updates=[]
    for path,expected in sources.items():
        raw=fetch_source(path)
        cb.need(len(raw)==expected['bytes'] and cb.digest(raw)==expected['sha256'] and
                cb.git_blob(raw)==expected['git_blob'],'changed native source before preservation')
        obj=gh_write(base+'blobs','POST',{'encoding':'base64','content':base64.b64encode(raw).decode()})
        cb.need(obj['sha']==expected['git_blob'],'worker stored another blob')
        updates.append({'path':prefix+'/'+path,'mode':'100644','type':'blob','sha':obj['sha']})
    for _ in range(8):
        head=gh_json(base+'ref/heads/'+branch)['object']['sha']
        oldtree=gh_json(base+'commits/'+head)['tree']['sha']
        existing=mirror_tree(oldtree,prefix,sources,gh_json)
        if len(existing)==len(sources):return head
        missing=[u for u in updates if u['path'][len(prefix)+1:] not in existing]
        tree=gh_write(base+'trees','POST',{'base_tree':oldtree,'tree':missing})['sha']
        if tree==oldtree:return head
        commit=gh_write(base+'commits','POST',{'tree':tree,'parents':[head],
            'message':'Preserve the exact clean-fork Vega13 sources for '+request['part']})['sha']
        try:
            gh_write(base+'refs/heads/'+branch,'PATCH',{'sha':commit,'force':False})
            return commit
        except subprocess.CalledProcessError:
            now=gh_json(base+'ref/heads/'+branch)['object']['sha']
            if now==commit:return commit
            if now==head:raise
    raise RuntimeError('concurrent worker updates prevented writing the verified source mirror')

def source_mirror(request, sources, fetch_source=None, query=gh_json):
    """Find the durable loose-source copies consumed by the central signed publisher."""
    worker='research/math-fleet/w113'
    prefixes=[cb.WORKER+'/delivery/upstream-files',
              cb.WORKER+'/release/clean-batches/published-forks/'+request['fork_commit']+'/sources']
    if request['part']=='part-002':
        prefixes.insert(0,cb.WORKER+'/release/early-dependency/part-002-handoff/'+request['fork_parent']+'/sources')
    first=next(iter(sources))
    for prefix in prefixes:
        history=query('repos/'+ACCOUNT+'/commits?'+urlencode({'sha':worker,'path':prefix+'/'+first,'per_page':1}))
        if not history:continue
        head=history[0]['sha']
        cb.need(cb.SHA.fullmatch(head),'invalid worker source revision')
        root=history[0]['commit']['tree']['sha']
        actual=mirror_tree(root,prefix,sources,query)
        cb.need(set(actual)==set(sources),'worker source mirror is incomplete')
        return {'repo':ACCOUNT,'branch':worker,'commit':head,'prefix':prefix}
    if fetch_source is not None:
        revision=preserve_mirror(request,sources,fetch_source)
        prefix=prefixes[-1]
        tree=query('repos/'+ACCOUNT+'/git/commits/'+revision)['tree']['sha']
        verified=mirror_tree(tree,prefix,sources,query)
        cb.need(set(verified)==set(sources),'incomplete readback of newly preserved sources')
        return {'repo':ACCOUNT,'branch':worker,'commit':revision,'prefix':prefix}
    raise ValueError('unable to read back the registered worker source mirror')

def unpack(blob, destination):
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        names=z.namelist()
        cb.need(len(names)==len(set(names)) and z.testzip() is None,'bad aggregate archive')
        for item in z.infolist():
            path=Path(item.filename)
            cb.need(item.filename.rstrip('/')==path.as_posix() and not path.is_absolute() and '..' not in path.parts and '\\' not in item.filename,
                    'unexpected aggregate member path')
            if item.is_dir():continue
            target=destination/path
            target.parent.mkdir(parents=True,exist_ok=True)
            with z.open(item) as source,target.open('wb') as out:shutil.copyfileobj(source,out)

def write_part(request, binding, verdict, lanes, fetch_source, identity, index, mirror, out):
    part=request['part']
    head=request['fork_commit'];parent=request['fork_parent']
    cb.need(verdict['passed'] and verdict['published_commit']==head and verdict['published_parent']==parent,
            'aggregate does not verify the published one-parent fork')
    cb.need(verdict['part']==binding['part']==part and binding['fork']==request['fork']==cb.FORK and
            binding['branch']==request['branch'] and binding['fork_commit']==head and binding['fork_parent']==parent,
            'fork identity mismatch')
    cb.need(binding['original_index_sha256']==request['index_sha256'] and binding['original_packet_sha256']==request['packet_sha256'] and
            binding['registration_commit']==request['registration_commit'],'changed original receipt registration')
    cb.need(binding['plan_commit']==request['plan_commit']==index['registered_plan_commit']==cb.PLAN and
            binding['paths']==index['batch']['paths'] and binding['original_artifacts']==index['original_artifacts'] and
            binding['checker_base']==index['checker_base'] and
            binding['formal_provenance']['historical']['commit']==index['formal_conjectures'],
            'original batch or historical checker changed')
    active=binding['formal_provenance']['active']
    source_paths=binding['paths']
    cb.need(len(source_paths)==len(set(source_paths))==verdict['checked_files'] and
            set(source_paths)==set(verdict['results'])==set(binding['published_sources']),'incomplete source inventory')
    records=[];table=[]
    for target in source_paths:
        cb.need(cb.PATH.fullmatch(target),'unregistered Lean path')
        raw=fetch_source(target)
        want=binding['published_sources'][target];row=verdict['results'][target]
        cb.need(want['sha256']==row['source_sha256']==hash_bytes(raw) and
                want['git_blob']==cb.git_blob(raw) and want['bytes']==len(raw),'changed published source '+target)
        prior=index['source_files'][target]
        expected_prior={k:prior[k] for k in ('artifact_id','receipt_member','source_sha256','type')}
        cb.need(row['prior']==expected_prior and binding['original_verdicts'][target]==expected_prior,
                'original source-level native registration changed')
        original_zip=index['original_artifacts'][str(prior['artifact_id'])]
        name=row['directory'];cb.need(re.fullmatch(r'file-[0-9]{2}',name),'unexpected receipt path')
        folder=lanes.get(row['lane']);cb.need(folder is not None,'missing native lane')
        result=(folder/name/'verdict.json').read_bytes()
        lint=json.loads((folder/name/'lint.json').read_bytes());native=json.loads(result)
        proof=target.startswith('proofs/')
        cb.need(hash_bytes(result)==row['raw_file_sha256']['verdict.json'] and lint['file']==native['file']==target and
                lint.get('ok') is True and native.get('ok') is True and native['verdict']=='accepted' and
                not native.get('errors') and native['type']==('step' if proof else 'reduction') and
                (not proof or native.get('polarity')=='proof') and row['checker_exit']==row['lint_exit']==0 and
                row['command'][:3]==['bash','tools/check.sh',target], 'unaccepted source '+target)
        source=ARCHIVE+'/'+target;receipt=ARCHIVE+'/receipts/'+Path(target).stem+'.json'
        for path,data in ((source,raw),(receipt,result)):
            f=out/path;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(data)
        records.append({'path':target,'kind':'new exact proof' if proof else 'new exact reduction',
                        'blob':want['git_blob'],'sha256':want['sha256'],'source':source,'receipt':receipt,
                        'receipt_sha256':hash_bytes(result),'checked_against':parent,'clean_fork_head':head,
                        'compatible_release_base':parent,'original_verdict_member':prior['receipt_member'],
                        'original_zip_id':prior['artifact_id'],'original_zip_sha256':original_zip['sha256'],
                        'original_zip_run':original_zip.get('github_run',original_zip.get('run')),
                        'formal_commit':active['commit'],'mathlib_commit':active['mathlib'],'author_worker':'w113',
                        'source_repo':mirror['repo'],'source_branch':mirror['branch'],'source_commit':mirror['commit'],
                        'source_path':mirror['prefix']+'/'+target,'clean_fork':cb.FORK,'clean_fork_branch':request['branch'],
                        'receipt_run':f'https://github.com/{ACCOUNT}/actions/runs/'+str(identity['run']),
                        'receipt_zip_id':identity['id'],'receipt_zip_sha256':'sha256:'+identity['sha256']})
        table.append(f'| `{target}` | `{want["sha256"]}` |')
    title='[batch] Erdős 128 weighted Vega13 pentagon-light case, '+part
    body=('Agent: Codex\nModel: GPT-6\n\n'+
          f'This batch contains {len(records)} proof and reduction files for the pentagon-light weighted Vega13 case of Erdős 128. '+
          f'Each source passed the original upstream checker and a second check on fork commit `{head}`, based on `{parent}`.\n\n'+
          f'[Clean Lean checker and original logs](https://github.com/{ACCOUNT}/actions/runs/{identity["run"]})\n\n'+
          '| File | Verified SHA-256 |\n|---|---|\n'+'\n'.join(table)+'\n')
    cb.need(len(body)<65536,'PR body exceeds GitHub limit')
    (out/'PR-title.txt').write_text(title+'\n');(out/'PR-body.md').write_text(body)
    (out/'ready-entries.json').write_bytes(json_bytes(records))
    return {'status':'READY_FOR_PUBLISH','part':part,'fork_head':head,'upstream_base':parent,
            'required_sources':binding['prerequisites'],'original_registration':request['registration_commit'],
            'original_index_sha256':request['index_sha256'],'original_packet_sha256':request['packet_sha256'],
            'original_clean_artifact':identity,'files':len(records),'target_rows':'ready-entries.json',
            'source_and_verdict_root':ARCHIVE,'upstream_pr':None,'signed_submission':None}

def main(request_path, fork, run, artifact_id, zip_path, destination, worker_repo=None):
    req=cb.marker(request_path);packed=zip_path.read_bytes()
    artifact=gh_json(f'repos/{ACCOUNT}/actions/artifacts/{artifact_id}')
    execution=gh_json(f'repos/{ACCOUNT}/actions/runs/{run}')
    identity=archive_identity(run,artifact_id,req,packed,artifact,execution)
    identity['successful_aggregate_jobs']=verified_job(run,identity)
    with tempfile.TemporaryDirectory() as directory:
        unzipped=Path(directory)/'native';unzipped.mkdir()
        unpack(packed,unzipped)
        binding=(unzipped/'binding.json').read_bytes();b=json.loads(binding)
        original=json.loads((unzipped/'batch-verdict.json').read_bytes())
        output=Path(directory)/'replayed.json'
        cb.merge(SimpleNamespace(binding=unzipped/'binding.json',binding_sha256=hash_bytes(binding),
                                 results=unzipped/'lanes',out=output))
        cb.need(json.loads(output.read_bytes())==original,'fresh aggregate replay disagrees with original')
        lanes={json.loads(p.read_bytes())['lane']:p.parent for p in (unzipped/'lanes').rglob('lane.json')}
        batch,files,idx,ix,packet=original_inputs(req,Path(directory))
        live=cb.verify_fork(req,batch,files,idx['checker_base'],fork,live=True)
        for key in ('fork_commit','fork_parent','published_sources','prerequisites','stock_checker','paths'):
            cb.need(live[key]==b[key],'current public fork disagrees with checker binding: '+key)
        cb.need(not cb.git(fork,'ls-tree',live['upstream']['commit'],'--',*batch['paths']),
                'a target already exists on current upstream')
        mirror=source_mirror(req,b['published_sources'],lambda p:cb.git_object(fork,req['fork_commit'],p))
        # Each emitted source is read directly from its published Git object.
        parent=destination.parent;parent.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as temp:
            out=Path(temp)/'packet';out.mkdir()
            doc=write_part(req,b,original,lanes,lambda p:cb.git_object(fork,req['fork_commit'],p),identity,idx,mirror,out)
            doc['upstream_at_clean_check']=b['upstream']['commit']
            doc['signed_intake_source_mirror']=mirror
            doc['original_registration_files']=[ix.name,packet.name]
            shutil.copyfile(ix,out/ix.name);shutil.copyfile(packet,out/packet.name)
            (out/'READY_FOR_PUBLISH.json').write_bytes(json_bytes(doc));(out/'original-clean.zip').write_bytes(packed)
            install_packet(out,destination)
    result={'packet':doc,'current_upstream_rechecked':live['upstream']['commit']}
    if worker_repo is not None:
        remote=cb.git(worker_repo,'remote','get-url','--push','origin').decode().strip().removesuffix('.git')
        cb.need(remote in ('https://github.com/'+ACCOUNT,'git@github.com:'+ACCOUNT,'ssh://git@github.com/'+ACCOUNT),
                'worker checkout has a different destination repository')
        result['worker_registration']=persist(worker_repo,destination,req['part'],req['fork_commit'])
    print(json.dumps(result,sort_keys=True))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('request',type=Path);ap.add_argument('fork',type=Path)
    ap.add_argument('run',type=int);ap.add_argument('artifact',type=int)
    ap.add_argument('original_clean_zip',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--worker-checkout',type=Path,help='Register the complete packet on the W113 worker branch')
    a=ap.parse_args();main(a.request,a.fork,a.run,a.artifact,a.original_clean_zip,a.output,a.worker_checkout)
