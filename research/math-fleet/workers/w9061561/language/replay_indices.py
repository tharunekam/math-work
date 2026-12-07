"""Rebuild both independent native controls and cross-check the exact weighted transfer."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from index_density import counts

root = Path(__file__).resolve().parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    report = {'source_commit':os.getenv('GITHUB_SHA'), 'commands':[],
              'compiler':subprocess.check_output(['c++','--version'],text=True).splitlines()[0]}
    with tempfile.TemporaryDirectory() as temp:
        def run(args):
            started=time.monotonic()
            proc=subprocess.run(args,cwd=root,capture_output=True,text=True)
            report['commands'].append({'command':list(map(str,args)),'exit':proc.returncode,
                                       'stdout':proc.stdout,'stderr':proc.stderr,
                                       'seconds':round(time.monotonic()-started,3)})
            if proc.returncode or proc.stderr:
                raise RuntimeError(report['commands'][-1])
            return proc.stdout
        compiled={}
        for name in ('independent_tail','index_enumeration'):
            target=Path(temp)/name
            run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',name+'.cpp','-o',str(target)])
            compiled[name]=str(target)
        original=run([compiled['independent_tail']])
        assert original==(root/'tail-18.txt').read_text()
        weighted=run([compiled['independent_tail'],'--index-weights'])
        assert weighted==(root/'index-tail-18.txt').read_text()
        census=run([compiled['index_enumeration'],'10'])
    calculated=counts(18,160)
    assert calculated==json.loads((root/'index-density.json').read_bytes())
    assert calculated['state_counts_at_precision']==[list(map(int,r.split())) for r in weighted.splitlines()]
    assert calculated['table'][:10] and [(r['digits'],r['admissible_even_index_classes']) for r in calculated['table'][:10]]==[tuple(map(int,r.split())) for r in census.splitlines()]
    assert census==(root/'index-enumeration.txt').read_text()
    report['status']='passed'
    report['weighted_boundaries']=len(calculated['state_counts_at_precision'])
    report['indices_enumerated']=sum(10**k for k in range(1,11))
    names=['index_density.py','joint_density.py','verify_language.py','independent_tail.cpp',
           'index_enumeration.cpp','index-density.json','index-tail-18.txt','index-enumeration.txt']
    report['sha256']={name:sha((root/name).read_bytes()) for name in names}
    (root/'index-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report['indices_enumerated'],report['weighted_boundaries'],report['status'])


if __name__=='__main__':
    main()
