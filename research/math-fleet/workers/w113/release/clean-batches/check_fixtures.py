"""Exercise registration, clean Git deltas and receipt aggregation using actual accepted files."""
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile
from types import SimpleNamespace
import urllib.request
import zipfile

import clean_batch as c


def test(plan, checker, packet, root_registry, out, formal):
    plan,checker,packet,out=map(Path,(plan,checker,packet,out))
    ixp=packet/'part-002-index.json';idx=json.loads(ixp.read_bytes())
    batch=idx['batch'];m={'part':batch['id'],'branch':batch['branch'],'fork':c.FORK,'plan_commit':c.PLAN,
        'registration_commit':'ff7880f0e8bb40f0382e01675fa9de77b3ecf2b9','index_sha256':c.digest(ixp.read_bytes()),
        'packet_sha256':idx['packet']['sha256'],'registration_index':c.WORKER+'/release/early-dependency/part-002-index.json'}
    _,files=c.read_plan(plan,m);c.registration(m,batch,files,ixp)
    control=json.loads(Path(root_registry).read_bytes())
    actual='6ebe27797618dc81873f5510f80019211833218c';parent='e49b333098e13e030562f10232bcdb2367e9a9f8'
    b1=json.loads((plan/c.WORKER/'release/final/full-plan/batches.json').read_bytes())[0]
    target=b1['paths'][0];prior=control['files'][target]
    subprocess.run(['git','-C',str(checker),'checkout','--quiet','--detach',actual],check=True)
    first={**m,'part':'part-001','branch':b1['branch'],'fork_commit':actual,'fork_parent':parent,
           'registration_commit':'f30778b31e45f806ce9084de2afdbec9930e4af1','index_sha256':c.digest(Path(root_registry).read_bytes()),
           'packet_sha256':prior['artifact_sha256']}
    true_root=c.verify_fork(first,b1,files,idx['checker_base'],checker)
    public_ref=c.git(checker,'ls-remote','https://github.com/'+c.FORK+'.git','refs/heads/'+first['branch']).decode().split()
    assert public_ref==[actual,'refs/heads/'+first['branch']]
    observed=json.loads(Path(__file__).with_name('part001-upstream-ancestry.json').read_bytes())
    main=observed['main_commit']
    assert observed['repository']==c.UPSTREAM and observed['ref']=='refs/heads/main' and parent in observed['reachable_commit_shas']
    prior_objects={p:c.git_blob(c.git_object(checker,parent,p)) for p in true_root['prerequisites']}
    c.check_upstream_files(checker,main,prior_objects)
    true_root['upstream']={**observed,'current_prerequisites':prior_objects}

    tmp=Path(tempfile.mkdtemp(prefix='w113-clean-batch-test-'));zpath=tmp/'root-verdict.zip'
    url='https://nightly.link/tharunekam/math-work/actions/artifacts/'+str(prior['artifact_id'])+'.zip'
    with urllib.request.urlopen(url,timeout=60) as f:zpath.write_bytes(f.read())
    assert c.digest(zpath.read_bytes())==prior['artifact_sha256']
    with zipfile.ZipFile(zpath) as z:
        verdict=json.loads(z.read('verdict.json'));assert verdict['file']==target and verdict['verdict']=='accepted'
        assert z.read('exit-code.txt').strip()==b'0'
        assert json.loads(z.read('manifest.json'))[target]==files[target]
    env=dict(os.environ,GIT_INDEX_FILE=str(tmp/'isolated-index'),
             GIT_AUTHOR_NAME='Structural fixture',GIT_AUTHOR_EMAIL='fixture@example.invalid',
             GIT_COMMITTER_NAME='Structural fixture',GIT_COMMITTER_EMAIL='fixture@example.invalid')
    def git(*options,data=None):
        return subprocess.check_output(['git','-C',str(checker),*options],env=env,input=data).strip()
    def children(rev):
        listing=git('ls-tree','-z',rev).rstrip(b'\0')
        return {v.split(b'\t',1)[1].decode():v for v in listing.split(b'\0') if v}
    def write_tree(items):
        data=b'\0'.join(items[k] for k in sorted(items))+b'\0'
        return git('mktree','--missing','-z',data=data).decode()
    dirs={sector:children(actual+':'+sector) for sector in ('proofs','reductions')}
    with tarfile.open(packet/'part-002.tar.xz') as tar:
        for path in batch['paths']:
            blob=git('hash-object','-w','--stdin',data=tar.extractfile('sources/'+path).read()).decode()
            assert blob==idx['source_files'][path]['source_git_blob']
            sector,name=path.split('/')
            assert name not in dirs[sector]
            dirs[sector][name]=('100644 blob '+blob+'\t'+name).encode()
    top=children(actual)
    for sector,items in dirs.items():
        top[sector]=('040000 tree '+write_tree(items)+'\t'+sector).encode()
    tree=write_tree(top)
    fixture=git('commit-tree',tree,'-p',actual,'-m','Local 16-target structural fixture').decode()
    subprocess.run(['git','-C',str(checker),'checkout','--quiet','--detach',fixture],check=True)
    m.update(fork_commit=fixture,fork_parent=actual,schema=1)
    bound=c.verify_fork(m,batch,files,idx['checker_base'],checker)
    bound['formal_provenance']=c.stock.bind_formal(bound['stock_checker'],formal)
    bound['original_verdicts']={p:{k:v for k,v in row.items() if k in ('artifact_id','receipt_member','source_sha256','type')} for p,row in idx['source_files'].items()}
    bound['lanes']=[{'lane':i//4,'paths':batch['paths'][i:i+4]} for i in range(0,len(batch['paths']),4)]
    expected_lint={}
    for path in batch['paths']:
        data=subprocess.check_output(['python3','-I','tools/lint.py',path,'data/catalog.json'],cwd=checker)
        result=json.loads(data);assert result['ok'] and result['file']==path
        expected_lint[path]=c.digest(data)
    binding=tmp/'bound.json';c.dump(binding,bound);binding_sha=c.digest(binding.read_bytes())
    raw=tmp/'archived-originals'
    for lane in bound['lanes']:
        results={};lane_dir=raw/str(lane['lane'])
        for j,p in enumerate(lane['paths']):
            f=lane_dir/f'file-{j:02}';f.mkdir(parents=True)
            r=idx['source_files'][p];prefix=r['receipt_member'].removesuffix('verdict.json')
            with zipfile.ZipFile(packet/(str(r['artifact_id'])+'.zip')) as z:
                for name in ('check.stdout','check.stderr','verdict.json','lint.json'):
                    (f/name).write_bytes(z.read(prefix+name))
                # These archived versions did not capture a separate lint stderr.
                (f/'lint.stderr').write_bytes(b'')
                command=z.read(prefix+'command.txt').decode().split()
            results[p]={'accepted':True,'lint_exit':0,'checker_exit':0,'source_sha256':files[p],
                        'prior':bound['original_verdicts'][p],'directory':f.name,'command':command,
                        'raw_file_sha256':{k.name:c.digest(k.read_bytes()) for k in f.iterdir()}}
        c.dump(lane_dir/'lane.json',dict(lane=lane['lane'],part=batch['id'],published_commit=fixture,
            binding_sha256=binding_sha,formal=c.FORMAL,mathlib=c.MATHLIB,results=results,
            target_probe={'identical_formal_tree':bound['formal_provenance']['active']['tree']} if lane['lane']==0 else None))
    merge=SimpleNamespace(binding=binding,binding_sha256=binding_sha,results=raw,out=tmp/'fixture-summary.json')
    c.merge(merge)
    failures={}
    def reject(name,fn):
        try:fn()
        except (ValueError,subprocess.CalledProcessError) as e:failures[name]=str(e)
        else:raise ValueError(name+' was not rejected')
    altered=dict(files);altered[batch['paths'][0]]='f'*64
    reject('modified_registered_source',lambda:c.verify_fork(m,batch,altered,idx['checker_base'],checker))
    reject('wrong_single_parent',lambda:c.verify_fork({**m,'fork_parent':parent},batch,files,idx['checker_base'],checker))
    reject('unregistered_extra_path',lambda:c.verify_fork(m,{**batch,'paths':batch['paths'][1:]},files,idx['checker_base'],checker))
    reject('unpublished_local_fixture',lambda:c.verify_fork(m,batch,files,idx['checker_base'],checker,live=True))
    reject('wrong_packet_digest',lambda:c.registration({**m,'packet_sha256':'f'*64},batch,files,ixp))
    r0=raw/'0/file-00/verdict.json';r0.write_bytes(r0.read_bytes()+b' ')
    reject('tampered_original_verdict',lambda:c.merge(merge))
    c.dump(out,{'actual_published_part_001':true_root,'part_001_original_archive':prior,'part_002_original_index_sha256':m['index_sha256'],
        'part_002_packet_sha256':m['packet_sha256'],'part_002_sources':len(batch['paths']),'part_002_original_zip_count':len(idx['original_artifacts']),
        'validated_original_types':{'proof_step':12,'reduction':4},'disposable_local_tree':tree,'disposable_local_commit':fixture,
        'tested_lane_sizes':[len(l['paths']) for l in bound['lanes']],'real_current_lints':expected_lint,
        'coverage_replayed_against_archived_original_verdicts':len(json.loads(Path(merge.out).read_bytes())['results']),
        'negative_controls':failures,'new_official_kernel_executions':0,'published_part_002_marker_created':False})
    subprocess.run(['git','-C',str(checker),'checkout','--quiet','--detach',actual],check=True)


if __name__=='__main__':
    import sys
    test(*sys.argv[1:])
