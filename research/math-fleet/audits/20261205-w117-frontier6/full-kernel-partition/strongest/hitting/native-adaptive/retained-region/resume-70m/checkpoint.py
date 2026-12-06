"""Checkpoint new, independently verified original proof fragments every 14 minutes of search."""
from pathlib import Path
import hashlib
import gzip
import re
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

BRANCH='research/math-fleet/aux-w117-frontier6'
PREFIX=Path('research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/retained-region/progress')
def sha(b):return hashlib.sha256(b).hexdigest()
def run(*args,cwd=None,strict=True):
    return subprocess.run(args,cwd=cwd,check=strict,capture_output=True)
def checkpoint(repo,folder,number,stage,old_count):
    lines=(folder/'nodes.jsonl').read_bytes().splitlines(keepends=True)
    fresh=lines[old_count:]
    if not fresh:return len(lines)
    rows=[json.loads(x) for x in fresh]
    final=json.loads((folder/'final.json').read_bytes());runcode=os.environ['GITHUB_RUN_ID']
    dest=PREFIX/runcode/str(number)/('stage-%02d'%stage)
    with tempfile.TemporaryDirectory(prefix='W117-source-delta-') as scratch:
        work=Path(scratch);source=work/'delta.tar';output=work/'publish';output.mkdir()
        (work/'delta.jsonl').write_bytes(b''.join(fresh));(work/'frontier.json').write_bytes((folder/'final.json').read_bytes())
        with tarfile.open(source,'w') as t:
            t.add(work/'delta.jsonl',arcname='delta.jsonl');t.add(work/'frontier.json',arcname='frontier.json')
            for r in rows:
                file=folder/'pieces'/(r['path']+'.u16.gz')
                assert file.is_file() and sha(file.read_bytes())==r['gzip_sha256']
                t.add(file,arcname='pieces/'+file.name)
        digest=hashlib.sha256();parts=[]
        with source.open('rb') as fp:
            while b:=fp.read(8*1024*1024):
                digest.update(b);p=output/('delta-%03d.tar.part'%len(parts));p.write_bytes(b)
                parts.append(dict(file=p.name,bytes=len(b),sha256=sha(b)))
        info=dict(head=os.environ['GITHUB_SHA'],run=runcode,id=number,stage=stage,previous_fragment_count=old_count,
                  cumulative_fragment_count=len(lines),new_original_ordinals=sum(r['nodes'] for r in rows),
                  cumulative_original_ordinals=final['counts']['words'],remaining_subtrees=len(final['remaining']),
                  complete=final['complete'],tar_sha256=digest.hexdigest(),parts=parts,whole_H4_proved=False)
        (output/'delta.json').write_text(json.dumps(info,indent=2)+'\n')
        for retry in range(12):
            run('git','fetch','--quiet','origin','refs/heads/'+BRANCH,cwd=repo)
            run('git','switch','--detach','FETCH_HEAD',cwd=repo)
            d=repo/dest;d.mkdir(parents=True,exist_ok=True)
            for f in output.iterdir():
                g=d/f.name
                if g.exists():assert sha(g.read_bytes())==sha(f.read_bytes())
                else:shutil.copyfile(f,g)
            run('git','add','--sparse','--',str(dest),cwd=repo)
            if not run('git','diff','--cached','--quiet',cwd=repo,strict=False).returncode:break
            run('git','-c','user.name=W117 original proof verifier','-c','user.email=41898282+github-actions[bot]@users.noreply.github.com',
                'commit','-m',f"W117 retain {info['new_original_ordinals']} source ordinals across {len(rows)} signed subtrees of {number}",cwd=repo)
            p=run('git','push','origin','HEAD:refs/heads/'+BRANCH,cwd=repo,strict=False)
            if not p.returncode:break
            if not any(k in p.stderr for k in [b'non-fast-forward',b'fetch first',b'stale info']):raise RuntimeError(p.stderr)
            time.sleep(5+retry)
        else:raise RuntimeError('repeated auxiliary branch movement')
        print('Saved original proof stage',stage,info['new_original_ordinals'],info['remaining_subtrees'],flush=True)
    return len(lines)
def restore_base(repo,working,number,target):
    prior=target['prior'];assert prior['id']==number and not prior['complete'] and prior['words']==70_000_000
    ref=prior['archive_commit'];where=Path(prior['archive_path'])
    assert len(ref)==40 and str(where).endswith('/'+str(number)+'/attempt-1')
    run('git','fetch','--quiet','origin',ref,cwd=repo)
    manifest=json.loads(run('git','show',ref+':'+str(where/'archive.json'),cwd=repo).stdout)
    assert manifest['canonical_id']==number and not manifest['complete'] and manifest['tar_sha256']==prior['source_joined_tar_sha256']
    assert manifest['counts']['words']==prior['words'] and manifest['remaining_count']==prior['remaining']
    working.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        tar=Path(tmp)/'old.tar';digest=hashlib.sha256()
        with tar.open('wb') as fp:
            for part in manifest['parts']:
                n=part['file'];assert Path(n).name==n
                b=run('git','show',ref+':'+str(where/n),cwd=repo).stdout
                assert len(b)==part['bytes'] and sha(b)==part['sha256'];digest.update(b);fp.write(b)
        assert digest.hexdigest()==manifest['tar_sha256']
        with tarfile.open(tar,'r:')as source:
            for e in source:
                assert e.isfile() and (e.name in ('final.json','nodes.jsonl') or re.fullmatch(r'pieces/r(?:[.]\d+)*[.]u16[.]gz',e.name))
                dest=working/e.name;dest.parent.mkdir(parents=True,exist_ok=True)
                with dest.open('wb')as out:shutil.copyfileobj(source.extractfile(e),out)
    return manifest['counts']['fragments']

def restore_progress(repo,working,number,base_count):
    """Read accepted earlier attempt deltas from this same immutable workflow run."""
    run('git','fetch','--quiet','origin','refs/heads/'+BRANCH,cwd=repo)
    run('git','switch','--detach','FETCH_HEAD',cwd=repo)
    prefix=PREFIX/os.environ['GITHUB_RUN_ID']/str(number)
    names=run('git','ls-tree','-r','--name-only','HEAD','--',str(prefix),cwd=repo).stdout.decode().splitlines()
    files=sorted(p for p in names if p.endswith('/delta.json'))
    if not files:return base_count,0
    working.mkdir(parents=True,exist_ok=True);(working/'pieces').mkdir(exist_ok=True)
    seen={json.loads(x)['path'] for x in (working/'nodes.jsonl').read_bytes().splitlines()};count=len(seen);assert count==base_count
    with (working/'nodes.jsonl').open('ab') as log:
        for stage,entry in enumerate(files,1):
            root=Path(entry).parent
            md=json.loads(run('git','show','HEAD:'+entry,cwd=repo).stdout)
            assert md['stage']==stage and md['id']==number and md['head']==os.environ['GITHUB_SHA'] and md['run']==os.environ['GITHUB_RUN_ID']
            assert md['previous_fragment_count']==count
            with tempfile.TemporaryDirectory() as loc:
                item=Path(loc)/'delta.tar';h=hashlib.sha256()
                with item.open('wb')as dest:
                    for part in md['parts']:
                        name=part['file'];assert Path(name).name==name
                        b=run('git','show','HEAD:'+str(root/name),cwd=repo).stdout
                        assert len(b)==part['bytes'] and sha(b)==part['sha256'];dest.write(b);h.update(b)
                assert h.hexdigest()==md['tar_sha256']
                with tarfile.open(item,'r:')as t:
                    lines=t.extractfile('delta.jsonl').read()
                    for line in lines.splitlines():
                        r=json.loads(line);label=r['path'];assert label not in seen and re.fullmatch(r'r(?:[.]\d+)*',label)
                        gz=t.extractfile('pieces/'+label+'.u16.gz').read();assert sha(gz)==r['gzip_sha256']
                        raw=gzip.decompress(gz);assert sha(raw)==r['raw_sha256'] and len(raw)==2*r['nodes']
                        (working/'pieces'/(label+'.u16.gz')).write_bytes(gz);seen.add(label);count+=1
                    log.write(lines)
                    (working/'final.json').write_bytes(t.extractfile('frontier.json').read())
            assert md['cumulative_fragment_count']==count
    print('Recovered and hashed genuine previous attempt',number,count,'source fragments',flush=True)
    return count,len(files)

# All program paths are resolved before authentic proof output changes the shared auxiliary ref.
repo,driver,geometry,formula,roster,planfile,prior,number,workspace=sys.argv[1:]
repo=Path(repo).resolve();number=int(number);working=Path(workspace).resolve();plan=json.loads(Path(planfile).read_bytes())
arguments=['node','--max-old-space-size=5500',str(Path(driver).resolve()),str(Path(geometry).resolve()),'solve',
           str(Path(formula).resolve()),str(Path(roster).resolve()),str(Path(planfile).resolve()),str(Path(prior).resolve()),str(number),str(working)]
target=next(x for x in plan['targets']if x['id']==number)
base_count=restore_base(repo,working,number,target)
old_count,stage=restore_progress(repo,working,number,base_count)
if json.loads((working/'final.json').read_bytes())['complete']:
    subprocess.run(arguments,check=True)
verify=arguments.copy();verify[4]='verify';subprocess.run(verify,check=True)
print('Authenticated retained prior base',number,old_count,'fragments and 70000000 source ordinals',flush=True)
deadline=time.monotonic()+plan['minutes_per_case']*60
env=dict(os.environ,W117_SEGMENT_MINUTES='14',W117_SEGMENT_WORDS=str(plan['segment_word_limit']))
while time.monotonic()<deadline and not json.loads((working/'final.json').read_bytes())['complete']:
    stage+=1;subprocess.run(arguments,env=env,check=True)
    last=json.loads((working/'final.json').read_bytes())
    old_count=checkpoint(repo,working,number,stage,old_count)
    if last['complete'] or last['counts']['words']>=plan['word_limit']:break
arguments[4]='verify';subprocess.run(arguments,check=True)
