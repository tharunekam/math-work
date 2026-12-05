"""Assemble W138's verified five-file follow-up and its full seven-node proof receipt."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile
from stock_chain import accepted, blob, hashes, sha, theorem, ROOT, RED, INNER, VERSION, FORMAL, MATHLIB, STOCK
from strict_verdict import inspect_archive

FILES = {
    'outer': (RED, 47511715949,145648274695,15931431578,'fce630a239e93eac059bc14e9824fb01d8756e7db09e2c756b73a567b44032c8'),
    'tf': (RED+'.H3',47511715949,145648274397,15929608509,'409f6c33a027d877414cd56e3f4e4fefd2fda6cdb3e192a1527482a74ebe119b'),
    'inner': (INNER,47511091390,145646281405,15930079011,'50118fba10d97056a321a6b1fb147e6802c0046f26a58b00afa8f707ace68574'),
    'ft-false': (INNER+'.H1',47511091390,145646281188,15930941147,'31e7426a754285017edb3c899d701152f15c99316eb2227c6aa695efa0b8e800'),
    'ft-true': (INNER+'.H2',47511091390,145646281366,15930787664,'ec8a413411bcc2f7379e74ba7f097ba0de4d12646aecec921b26b4fc703e1ec6'),
    'ff': (RED+'.H1',47511091390,145646281372,15931001920,'2620cc8eb1f33b1f53ada6c55289fe73b117b602663e0743d86e89fe09f9d0f4'),
    'tt': (RED+'.H4',47511091390,145646281347,15930953011,'ad0ee7a850d80d2b388428e4e43018f17e3415f68efc0d6b1c9232ce1a78ba63'),
}
SIGNED=('outer','tf')
NEXT=('inner','ft-false','ft-true','ff','tt')
W='research/math-fleet/workers/w138/'
PREVIOUS='7cfdf4d509ea8f17cf5804e19342916093f0921a'
SOURCE_COMMIT='96ee064acd074d4cc0c037a0d09c3c7fb60b0c63'

def main(pkg,repository,base):
    out=pkg/'release';out.mkdir(exist_ok=True)
    catalog=json.loads((pkg/'manifest.json').read_bytes())
    input_root=pkg/'input'; result={}
    for key,(pid,run,job,aid,sha256) in FILES.items():
        archive=pkg/'checks'/(key+'.zip')
        assert sha(archive.read_bytes())==sha256
        with zipfile.ZipFile(archive) as z:
            vv=z.read('verdict.json');v=json.loads(vv);p=v['file']
            target=(ROOT if key=='outer' else RED+'.H2' if key=='inner' else pid)
            expected_arity={'outer':4,'inner':2}.get(key,0)
            assert accepted(v,target,expected_arity)==[]
            if key not in SIGNED: inspect_archive(archive,sha256,input_root,catalog)
            else:
                assert z.read('submission-tree.txt').decode().strip()==PREVIOUS
                assert z.read('revisions.txt').decode().splitlines()==['c1354a8e1b374f54971c39521ecd21c2a18891b4',FORMAL,MATHLIB,'446a053737c2a546978f5367e9ea71ba9c303a02']
            sums=hashes(z.read('SHA256SUMS'));assert set(sums)|{'SHA256SUMS'}==set(z.namelist())
            assert all(sha(z.read(f))==val for f,val in sums.items())
            assert z.read('checker.exit').strip()==z.read('lint.exit').strip()==b'0'
            raw=(input_root/p).read_bytes();assert raw==z.read('submission.lean')
            expected=next(row for row in catalog['inputs'] if row['path']==p)
            assert blob(raw)==expected['blob']==z.read('source.blob').decode().strip()
            assert sha(raw)==expected['sha256']
            pins=hashes(z.read('canonical-inputs.sha256'));assert pins['tools/check.sh']==STOCK
            assert all(pins[q['path']]==q['sha256'] for q in catalog['inputs'] if q['origin']=='upstream')
            if key=='tf':assert pins[result['outer']['path']]==result['outer']['source_sha256']
            result[key]=dict(path=p,target=v['target'],premises=[theorem(pid+'.H'+str(i+1)) for i in range(expected_arity)],
                command=z.read('command.txt').decode().strip(),source_blob=blob(raw),source_sha256=sha(raw),bytes=len(raw),
                checker_exit=0,verdict='accepted',warning_count=0,axioms=['propext','Classical.choice','Quot.sound'],
                run=run,job=job,artifact=aid,archive_sha256=sha256,verdict_sha256=sha(vv),
                canonical_base=z.read('revisions.txt').decode().splitlines()[0],lean=z.read('lean-version.txt').decode().strip(),
                receipt_path=W+({'outer':'delivery/exact-tree-outer.zip','tf':'delivery/exact-tree-h3.zip'}.get(key,'checks/strict/'+key+'/checker.zip')))
    assert result['outer']['premises']==[result[k]['target'] for k in ('ff','inner','tf','tt')]
    assert result['inner']['premises']==[result[k]['target'] for k in ('ft-false','ft-true')]
    assert sum(v['bytes'] for k,v in result.items() if k in NEXT)==1551962
    env=dict(os.environ,GIT_INDEX_FILE=str(pkg/'tree.index'),GIT_AUTHOR_NAME='Math Fleet',GIT_COMMITTER_NAME='Math Fleet',
        GIT_AUTHOR_EMAIL='math-fleet@users.noreply.github.com',GIT_COMMITTER_EMAIL='math-fleet@users.noreply.github.com',
        GIT_AUTHOR_DATE='2026-12-05T11:55:00Z',GIT_COMMITTER_DATE='2026-12-05T11:55:00Z')
    def git(*args,data=None):
        return subprocess.check_output(['git','--git-dir='+str(repository),*args],env=env,input=data).decode().strip()
    assert len(base)==40
    for q in catalog['inputs']:
        if q['origin']=='upstream':assert git('rev-parse',base+':'+q['path'])==q['blob']
    assert git('ls-tree',base,'--',*(v['path'] for v in result.values()))==''
    git('read-tree',base)
    stack=[];parent=base
    for name,keys in [('published-pair',SIGNED),('verified-followup',NEXT)]:
        for k in keys:
            v=result[k];p=v['path'];raw=(input_root/p).read_bytes()
            assert git('hash-object','-w','--stdin',data=raw)==v['source_blob']
            git('update-index','--add','--cacheinfo','100644,'+v['source_blob']+','+p)
        tree=git('write-tree','--missing-ok')
        commit=git('commit-tree',tree,'-p',parent,'-m','W138 '+name)
        expected_paths={result[k]['path'] for k in keys}
        diff=git('diff-tree','--no-commit-id','--name-only','-r',parent,commit).splitlines()
        assert set(diff)==expected_paths
        git('update-ref','refs/heads/w138-release-'+name,commit)
        stack.append(dict(name=name,parent=parent,tree=tree,commit=commit,added=diff));parent=commit
    title='[batch] Erdős 107: close the remaining branches of the 16-point seven-sign case'
    body='This batch closes the remaining branches of `'+ROOT+'` on sixteen ordered indices. The four-way reduction and its true–false proof were submitted in [receipt 37755](https://lefttosolve.com/r/37755) and [receipt 37754](https://lefttosolve.com/r/37754). The five additions give direct proofs in the false–false and true–true cases, split the false–true case on the sign of (12,13,14), and prove both resulting cases. Each leaf uses Lean-checked unit propagation on the geometric clauses.\n\n'
    body+='| Addition | Upstream checker | Verified Git blob |\n| --- | --- | --- |\n'
    labels={'inner':'False–true reduction','ft-false':'False–true–false proof','ft-true':'False–true–true proof','ff':'False–false proof','tt':'True–true proof'}
    for key in NEXT:
        v=result[key]
        body+='| '+labels[key]+' | [accepted, zero warnings](https://github.com/tharunekam/math-work/actions/runs/'+str(v['run'])+'/job/'+str(v['job'])+') | `'+v['source_blob']+'` |\n'
        dest=out/v['path'];dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(input_root/v['path'],dest)
    body+='\nAll seven files passed the unchanged upstream checker using Lean 4.33.1, Formal Conjectures `'+FORMAL+'`, and Mathlib `'+MATHLIB+'`. The kernel audits contain only `propext`, `Classical.choice`, and `Quot.sound`. The exact registered target is `'+result['outer']['target']+'`.\n'
    (out/'PR.md').write_text(body)
    receipt=dict(status='READY_FOR_PUBLISH',worker='w138',problem=ROOT,target=theorem(ROOT),clean_stock_graph_closed=True,
        normalized_files_accepted=7,undischarged_case_premises=[],source_holes=0,axioms=['propext','Classical.choice','Quot.sound'],
        formal=FORMAL,mathlib=MATHLIB,lean_commit=VERSION,stock_checker_sha256=STOCK,canonical_ancestor_inputs=catalog['inputs'][:7],
        files=result,registered_source_snapshot=SOURCE_COMMIT,canonical_base_observed=base,stage_commits=stack,
        status_scope='The five follow-up source paths are complete and verified. The pair is already signed; first poll upstream for the four-way reducer, then materialize these five only and run the checker again on that live base.',
        signed={'batch':'219be11b07c6596dadcb060a','outer':37755,'tf':37754},
        next_paths=[result[k]['path'] for k in NEXT],target_repository='lefttosolve2/open-math-agents',target_branch='main',submission_fork='tharunekam/open-math-agents',
        proposed_pr_title=title,proposed_pr_body=body,independent_linked_theorem_run=47513164255)
    (out/'READY_FOR_PUBLISH.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
    print(base,stack[0]['tree'],stack[1]['tree'],stack[1]['commit'],len(result),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('package',type=Path);p.add_argument('repository',type=Path);p.add_argument('base')
    a=p.parse_args();main(a.package,a.repository,a.base)
