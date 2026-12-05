"""Exercise current stock provenance and its tamper controls in a scratch Git repository."""
import json
from pathlib import Path
import subprocess
import tempfile
import sys

import clean_batch as batch
import stock_checker as stock

ORIGINAL = 'e49b333098e13e030562f10232bcdb2367e9a9f8'
CURRENT = 'f97ead2fcafe1e6643ad7760676cbe567e7fb1a4'
HISTORICAL = '25c248ed94754e6a5aefc04211cdee17c6ff7b8c'


def replace_path(repo, ref, path, data):
    """Build only the Git trees along one path; leave the fork and every real ref untouched."""
    def git(*args, payload=None):
        return subprocess.check_output(['git', '-C', str(repo), *args], input=payload)
    parts=path.split('/')
    oid=git('hash-object','-w','--stdin',payload=data).decode().strip()
    for i in reversed(range(len(parts))):
        location=ref + (':'+'/'.join(parts[:i]) if i else '^{tree}')
        entries=git('ls-tree','-z',location).rstrip(b'\0').split(b'\0')
        new=[]
        for entry in entries:
            mode_type_oid, name=entry.split(b'\t',1)
            if name.decode()==parts[i]:
                mode, typ, _ = mode_type_oid.split()
                entry=mode+b' '+typ+b' '+oid.encode()+b'\t'+name
            new.append(entry)
        oid=git('mktree','-z','--missing',payload=b'\0'.join(new)+b'\0').decode().strip()
    return oid


def run(repo, formal, output):
    report=stock.stock_binding(repo,ORIGINAL,CURRENT,CURRENT)
    assert report['historical']['tools_tree']=='ff744ae408df214f4bc01bdc9f7de86c2468d33c'
    assert report['active']['tools_tree']=='ef608cd11eed195056e0f417c4a5b84f58598d6d'
    assert report['active']['catalog_blob']==report['historical']['catalog_blob']=='a9ce8999fa8f93813d0477e74a15f82f63133996'
    assert [r['path'] for r in report['changes']]==['tools/git_merge.sh']
    assert report['active']['file_sha256']==report['historical']['file_sha256']
    original_registration=stock.stock_binding(repo,HISTORICAL,CURRENT,CURRENT)
    fc=stock.bind_formal(report,formal)
    assert fc['historical']==fc['active'] and fc['active']['mathlib']==batch.MATHLIB
    assert fc['active']['toolchain']=='leanprover/lean4:v4.33.1'
    cat=json.loads(stock.git(repo,'show',CURRENT+':data/catalog.json'))
    cat['problems'][0]['title']+=' (unrelated control)'
    independent=replace_path(repo,CURRENT,'data/catalog.json',json.dumps(cat).encode())
    unrelated=stock.stock_binding(repo,ORIGINAL,independent,independent)
    assert unrelated['active']['catalog_blob']!=unrelated['historical']['catalog_blob']
    historical_check=stock.git(repo,'show',CURRENT+':tools/check.sh')
    modified=replace_path(repo,CURRENT,'tools/check.sh',historical_check+b'\n# fixture\n')
    updated=stock.stock_binding(repo,ORIGINAL,modified,modified)
    assert updated['active']['file_sha256']['tools/check.sh']!=updated['historical']['file_sha256']['tools/check.sh']
    target=next(r for r in cat['problems'] if r['id']==stock.TARGET)
    target['lean']=target['lean'].replace('50 *','51 *')
    changed=replace_path(repo,CURRENT,'data/catalog.json',json.dumps(cat).encode())
    failures={}
    def reject(key,call):
        try:
            call()
        except ValueError as e:
            failures[key]=str(e)
        else:
            raise AssertionError(key+' unexpectedly passed')
    reject('fork_checker_edit',lambda:stock.stock_binding(repo,ORIGINAL,CURRENT,modified))
    reject('fork_catalog_edit',lambda:stock.stock_binding(repo,ORIGINAL,CURRENT,independent))
    reject('upstream_target_type_changed',lambda:stock.stock_binding(repo,ORIGINAL,changed,changed))
    reject('unmatched_active_formal_checkout',lambda:stock.check_environment(formal,{**fc['active'],'commit':'0'*40}))
    with tempfile.TemporaryDirectory(prefix='w113-formal-transition-') as tmp:
        # Change only the toolchain in a private copy of the authentic project tree.
        subprocess.run(['git','init','--quiet','--bare',tmp],check=True)
        objects=stock.git(formal,'rev-parse','--path-format=absolute','--git-path','objects').decode().strip()
        (Path(tmp)/'objects/info/alternates').write_text(objects+'\n')
        new_tree=replace_path(tmp,fc['active']['commit'],'lean-toolchain',b'leanprover/lean4:v4.34.0\n')
        new_commit=stock.git(tmp,'-c','user.name=Stock transition fixture','-c','user.email=fixture@example.invalid',
                             'commit-tree',new_tree,'-p',fc['active']['commit'],'-m','Local toolchain transition').decode().strip()
        alternate=json.loads(stock.git(repo,'show',CURRENT+':data/catalog.json'))
        alternate['meta']['upstreamCommit']=new_commit
        changed_pin=replace_path(repo,CURRENT,'data/catalog.json',json.dumps(alternate).encode())
        both=stock.bind_formal(stock.stock_binding(repo,ORIGINAL,changed_pin,changed_pin),tmp)
        assert both['active']['commit']==new_commit and both['historical']['commit']==fc['active']['commit']
        assert both['active']['lean_version']=='4.34.0' and both['historical']['lean_version']=='4.33.1'
        assert both['active']['file_sha256'][stock.TARGET_FILE]==fc['active']['file_sha256'][stock.TARGET_FILE]
        repin={'old':both['historical']['commit'],'active':new_commit,'active_toolchain':both['active']['toolchain'],
               'active_lean':both['active']['lean_version'],'requires_fresh_original_type_probe':True}
    first=stock.git(formal,'show',fc['active']['commit']+':'+stock.TARGET_FILE).decode()
    assert target['lean'].replace('51 *','50 *')+' := by' in first
    definitions={p: stock.sha(stock.git(repo,'show',CURRENT+':'+p)) for p in
                 batch.reductions('proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1.H1.lean')[:-1]}
    batch.dump(output,dict(actual_published_root_parent_to_current_main=report,
        original_part002_checker_to_current_main=original_registration,formal_provenance=fc,
        registered_ancestor_definitions_on_current_main=definitions,negative_controls=failures,
        accepted_unrelated_catalog_change=unrelated['active']['catalog_blob'],
        accepted_stock_checker_update=updated['active']['file_sha256']['tools/check.sh'],
        synthetic_formal_repin=repin,exact_declaration_probe=stock.probe_source(report['historical']['target']),
        created_remote_fork_or_marker=False, new_official_runs=0))


if __name__=='__main__':
    run(*sys.argv[1:])
