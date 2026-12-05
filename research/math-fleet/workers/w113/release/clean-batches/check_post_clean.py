"""Replay publication packing on 16 recorded original verdicts without filing any batch."""
import copy
import json
from pathlib import Path
import tarfile
import tempfile
from types import SimpleNamespace
import zipfile

import clean_batch as cb
import post_clean as pc


def run(plan, packet, output):
    ix=(packet/'part-002-index.json').read_bytes()
    idx=json.loads(ix)
    batch=idx['batch']
    # The identity belongs only to the dry run. A local replay cannot create a public clean check.
    request={'part':batch['id'],'fork':cb.FORK,'branch':batch['branch'],'fork_commit':'fixture-head',
             'fork_parent':'fixture-parent','plan_commit':cb.PLAN,'index_sha256':cb.digest(ix),
             'packet_sha256':idx['packet']['sha256'],'registration_commit':'ff7880f0e8bb40f0382e01675fa9de77b3ecf2b9',
             'registration_index':cb.WORKER+'/release/early-dependency/part-002-index.json'}
    ident={'run':0,'id':0,'sha256':'0'*64}
    def read(rev,p):
        if rev==cb.PLAN:
            assert p in [cb.WORKER+'/release/final/full-plan/'+x for x in ('batches.json','files.json')]
            return (plan/Path(p).name).read_bytes()
        assert rev==request['registration_commit'] and p.startswith(cb.WORKER+'/release/early-dependency/')
        return (packet/Path(p).name).read_bytes()
    failures={}
    def reject(name,f):
        try:f()
        except (ValueError,KeyError,FileNotFoundError) as exc:failures[name]=str(exc)
        else:raise AssertionError(name+' was accepted')
    with tempfile.TemporaryDirectory() as td:
        root=Path(td);b,files,registered,_,_=pc.original_inputs(request,root,read)
        assert b==batch and registered==idx
        sources={}
        with tarfile.open(packet/'part-002.tar.xz') as t:
            for p in batch['paths']:sources[p]=t.extractfile('sources/'+p).read()
        sr={p:{'sha256':cb.digest(data),'git_blob':cb.git_blob(data),'bytes':len(data)} for p,data in sources.items()}
        original={p:{k:r[k] for k in ('artifact_id','receipt_member','source_sha256','type')} for p,r in idx['source_files'].items()}
        formal={'commit':idx['formal_conjectures'],'tree':'archived-original','mathlib':cb.MATHLIB}
        bd={'part':batch['id'],'fork':cb.FORK,'fork_commit':request['fork_commit'],'fork_parent':request['fork_parent'],
            'branch':batch['branch'],'plan_commit':cb.PLAN,'original_index_sha256':request['index_sha256'],
            'original_packet_sha256':request['packet_sha256'],'registration_commit':request['registration_commit'],
            'paths':batch['paths'],'original_verdicts':original,'original_artifacts':idx['original_artifacts'],
            'published_sources':sr,'checker_base':idx['checker_base'],'tools_tree':'archived-original',
            'stock_checker':{},'formal_provenance':{'active':formal,'historical':formal},
            'prerequisites':batch['requires_paths'],'lanes':[{'lane':i//4,'paths':batch['paths'][i:i+4]} for i in range(0,16,4)]}
        bind=root/'binding.json';cb.dump(bind,bd);h=cb.digest(bind.read_bytes())
        lanes={};first=None
        for group in bd['lanes']:
            i=group['lane'];d=root/'lanes'/str(i);lanes[i]=d;results={}
            for j,p in enumerate(group['paths']):
                row=idx['source_files'][p];folder=d/f'file-{j:02}';folder.mkdir(parents=True)
                prefix=row['receipt_member'].removesuffix('verdict.json')
                with zipfile.ZipFile(packet/(str(row['artifact_id'])+'.zip')) as z:
                    for name in ('lint.json','verdict.json','check.stdout','check.stderr'):
                        (folder/name).write_bytes(z.read(prefix+name))
                    command=z.read(prefix+'command.txt').decode().split()
                    assert z.read(prefix+'exit-code.txt').strip()==b'0'
                (folder/'lint.stderr').write_bytes(b'')
                results[p]={'accepted':True,'checker_exit':0,'lint_exit':0,'source_sha256':files[p],
                            'prior':original[p],'directory':folder.name,'command':command,
                            'raw_file_sha256':{f.name:cb.digest(f.read_bytes()) for f in folder.iterdir()}}
                if first is None:first=folder
            cb.dump(d/'lane.json',{'part':bd['part'],'lane':i,'results':results,'binding_sha256':h,'formal':formal['commit'],
                    'mathlib':formal['mathlib'],'published_commit':bd['fork_commit'],
                    'target_probe':{'identical_formal_tree':formal['tree']} if i==0 else None})
        summary=root/'replayed.json'
        cmd=SimpleNamespace(binding=bind,binding_sha256=h,results=root/'lanes',out=summary)
        cb.merge(cmd);verdict=json.loads(summary.read_bytes())
        out=root/'preview';out.mkdir()
        mirror={'repo':pc.ACCOUNT,'branch':'research/math-fleet/w113','commit':'local-structural-replay','prefix':'fixture/sources'}
        def render(req=request,br=bd,v=verdict,src=sources,registration=idx):
            return pc.write_part(req,br,v,lanes,src.__getitem__,ident,registration,mirror,out)
        description=render();entries=json.loads((out/'ready-entries.json').read_bytes())
        body=(out/'PR-body.md').read_text()
        assert description['files']==len(entries)==16 and body.startswith('Agent: Codex\nModel: GPT-6\n')
        for e in entries:
            p=e['path'];prior=idx['source_files'][p];assert (out/e['source']).read_bytes()==sources[p]
            with zipfile.ZipFile(packet/(str(prior['artifact_id'])+'.zip')) as z:
                assert (out/e['receipt']).read_bytes()==z.read(prior['receipt_member'])
            assert e['original_zip_sha256']==idx['original_artifacts'][str(prior['artifact_id'])]['sha256']
            assert body.count('| `'+p+'` | `'+files[p]+'` |')==1
        first_path=batch['paths'][0];damaged=dict(sources);damaged[first_path]+=b' '
        reject('modified_Lean_source',lambda:render(src=damaged))
        reject('different_parent',lambda:render(req={**request,'fork_parent':'different'}))
        reject('omitted_target',lambda:render(br={**bd,'paths':bd['paths'][1:]}))
        reject('foreign_plan',lambda:render(registration={**idx,'registered_plan_commit':'0'*40}))
        bad=copy.deepcopy(verdict);bad['results'][first_path]['prior']['receipt_member']='other/verdict.json'
        reject('substituted_original_checker_member',lambda:render(v=bad))
        (first/'check.stdout').write_bytes((first/'check.stdout').read_bytes()+b' ')
        reject('altered_raw_checker_output',lambda:cb.merge(cmd))
        reject('foreign_artifact_execution',lambda:pc.archive_identity(7,8,request,b'x',
               {'workflow_run':{'head_sha':'a'*40}}, {'id':9,'repository':{'full_name':pc.ACCOUNT},'head_sha':'a'*40}))
        reject('changed_registration_archive',lambda:pc.original_inputs({**request,'packet_sha256':'0'*64},root,read))
        assert not (out/'READY_FOR_PUBLISH.json').exists()
        def copy_sample(name,data):
            q=root/name;q.mkdir();(q/'item').write_bytes(data);return q
        dest=root/'installed';pc.install_packet(copy_sample('first-write',b'accepted'),dest)
        pc.install_packet(copy_sample('identical-retry',b'accepted'),dest)
        reject('conflicting_republication',lambda:pc.install_packet(copy_sample('changed-retry',b'other'),dest))
        assert (dest/'item').read_bytes()==b'accepted'
        cb.dump(output,{'part':batch['id'],'sources':16,'proofs':12,'reductions':4,
               'source_bytes':sum(map(len,sources.values())),'original_zips':len(idx['original_artifacts']),
               'original_index_sha256':cb.digest(ix),'original_packet_sha256':idx['packet']['sha256'],
               'upstream_filename_hash_table_rows':16,'original_native_verdicts_replayed':16,
               'new_clean_kernel_executions':0,'created_publication_request':False,'upstream_filing':False,
               'negative_controls':failures})


if __name__=='__main__':
    import sys
    run(*(Path(a) for a in sys.argv[1:]))
