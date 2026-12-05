"""Exercise the positive-only archive trigger using real disposable Git objects."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace

import preserve_verified as pv


def git(root, *args):
    return subprocess.check_output(['git','-C',str(root),*args],text=True).strip()


def main():
    with TemporaryDirectory() as td:
        repo=Path(td)/'worker'
        repo.mkdir()
        git(repo,'init','--quiet')
        git(repo,'config','user.name','Fixture')
        git(repo,'config','user.email','fixture@example.invalid')
        (repo/'control').write_text('fixture\n')
        git(repo,'add','control')
        git(repo,'commit','--quiet','-m','base')
        initial=git(repo,'rev-parse','HEAD')
        path=repo/pv.PREFIX/'part-002.json'
        path.parent.mkdir(parents=True)
        positive={'part':'part-002','fork_commit':'7'*40,'clean_marker_commit':'2'*40,
                  'run':100,'artifact':200}
        def commit(value):
            path.write_text(json.dumps(value))
            git(repo,'add','.')
            git(repo,'commit','--quiet','-m','fixture change')
            return git(repo,'rev-parse','HEAD')
        out=Path(td)/'output'
        os.environ['GITHUB_OUTPUT']=str(out)
        def check(before,head,accepted):
            out.write_text('')
            try:
                pv.discover(SimpleNamespace(before=before,head=head,control=repo))
            except ValueError:
                assert not accepted
                return
            assert accepted
            data=json.loads(out.read_text().removeprefix('matrix='))
            assert data=={'include':[{'part':'part-002','file':pv.PREFIX+'part-002.json'}]}
        first=commit(positive)
        check(initial,first,True)
        check(first,first,False)
        check('0'*40,first,False)
        second=commit(dict(positive,run=101))
        check(first,second,False)
        reject=[dict(positive,run=True),dict(positive,artifact=-1),dict(positive,fork_commit='x'*40),
                dict(positive,part='part-003'),dict(positive,unrecognized=True)]
        for bad in reject:
            git(repo,'reset','--quiet','--hard',initial)
            path.parent.mkdir(parents=True,exist_ok=True)
            check(initial,commit(bad),False)
        print(json.dumps({'valid_added_requests':1,'rejected_controls':3+len(reject)}))


if __name__=='__main__':
    main()
