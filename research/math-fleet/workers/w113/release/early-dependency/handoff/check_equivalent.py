"""Verify commit-metadata independence on a published fork and the registered 16-source tree."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import handoff

def verify(source, fixture, output):
    public=json.loads(source.read_bytes())
    base=public['parents'][0]['sha'];tree=public['tree']['sha'];head=public['sha']
    def lookup(k,doc):
        def get(repo,path):
            assert repo==handoff.FK and path=='git/commits/'+k
            return doc
        return get
    assert handoff.equivalent_fork(head,base,tree,lookup(head,public))==head
    old=json.loads(fixture.read_bytes());p=old['local_fixture_base'];t=old['local_fixture_tree']
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.check_call(['git','init','--quiet','--bare',tmp])
        def commit(stamp):
            raw=(f'tree {t}\nparent {p}\nauthor Structural Replay <fixture@example.invalid> {stamp} +0000\n'
                 f'committer Structural Replay <fixture@example.invalid> {stamp} +0000\n\nCheck the original registered source tree.\n').encode()
            oid=subprocess.check_output(['git','-C',tmp,'hash-object','-w','-t','commit','--stdin'],input=raw).decode().strip()
            data=subprocess.check_output(['git','-C',tmp,'cat-file','commit',oid]).split(b'\n\n')[0].splitlines()
            return {'sha':oid,'tree':{'sha':data[0][5:].decode()},'parents':[{'sha':l[7:].decode()} for l in data if l.startswith(b'parent ')]}
        a,b=commit(1700000000),commit(1700000001);assert a['sha']!=b['sha']
        for d in (a,b):
            assert handoff.equivalent_fork(d['sha'],p,t,lookup(d['sha'],d))==d['sha']
        controls={}
        for name,d in {'additional_parent':{**b,'parents':b['parents']+[{'sha':head}]},
                       'different_parent':{**b,'parents':[{'sha':'1'*40}]},
                       'different_tree':{**b,'tree':{'sha':'1'*40}},
                       'different_API_object':{**b,'sha':a['sha']}}.items():
            try:handoff.equivalent_fork(b['sha'],p,t,lookup(b['sha'],d))
            except ValueError as exc:controls[name]=str(exc)
            else:raise AssertionError(name)
    handoff.cb.dump(output,{'published_single_file_commit':public,'registered_16_source_parent':p,'registered_16_source_tree':t,
        'different_local_commits_with_same_exact_change':[a['sha'],b['sha']],'negative_controls':controls,
        'original_source_packet_sha256':old['packet_sha256'],'new_external_ref':False,'checker_request_created':False})

if __name__=='__main__':
    verify(*(Path(x) for x in sys.argv[1:]))
