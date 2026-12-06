"""Regenerate and verify W870's exact Lean file from its archived geometric proof."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent

def invoke(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, **kwargs).stdout

def gather(items, root, repos):
    missing = {}
    def materialize(item, raw):
        sha = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        if sha != item['git'] or hashlib.sha256(raw).hexdigest() != item['sha256']:
            raise ValueError('Invalid Git object '+item['path'])
        dst = root / item['path']
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(raw)
    for item in items:
        for repo in repos:
            ret=subprocess.run(['git','-C',str(repo),'cat-file','blob',item['git']],capture_output=True)
            if ret.returncode == 0:
                materialize(item, ret.stdout)
                break
        else:
            missing.setdefault(item['repo'], []).append(item)
    if missing:
        git=root/'objects.git'
        invoke(['git','init','--bare','--quiet',str(git)])
        for repo, files in missing.items():
            data=''.join(x['git']+'\n' for x in files).encode()
            invoke(['git','-C',str(git),'fetch','--quiet','--no-tags','--no-write-fetch-head','--stdin',
                    'https://github.com/'+repo+'.git'], input=data)
            for item in files:
                materialize(item, invoke(['git','-C',str(git),'cat-file','blob',item['git']]))

def replay(root, expected, out):
    sys.path.insert(0, str(root/'support'))
    from case_spec import CaseSpec
    from finite_case import generate
    from generate_proof import read_template, preamble, make_data, endmatter
    from render_h2 import select_core, serial_rows
    from verify_payload import check
    c=CaseSpec.load(root/'case.json')
    p, part=c.problem.rsplit('.',1)
    name='R_'+p.replace('.','_')
    assert c.module=='OMAReductions.'+name and c.target=='OMA.'+name+'.'+part
    parent=(root/'official'/(p+'.lean')).read_text()
    stmt=re.search(r'(?ms)^def '+part+r' : Prop :=\s*(.*?)(?=^def H\d+ |^theorem |^open OMA\.|\Z)',parent)[1]
    src=stmt.split('¬ mono false 6 →',1)[1].split('joined 4 4 ∨ joined 5 3',1)[0]
    assert not re.sub(r'g\s+\d+\s+\d+\s+\d+\s*=\s*(?:true|false)|[\s()∧→]','',src)
    anchors=[(int(a),int(b),int(d),v=='true') for a,b,d,v in re.findall(r'g\s+(\d+)\s+(\d+)\s+(\d+)\s*=\s*(true|false)',src)]
    assert anchors==[a.key for a in c.anchors]
    n=sum(1 for _ in generate(c))
    cnf=root/'geometry.cnf'
    with cnf.open('w') as f:
        print('p cnf',560,n,file=f)
        for _,_,cl in generate(c):print(*cl,0,file=f)
    _, row_count=select_core(root/'proof.lrat.gz',c,root,generate)
    assert row_count==n
    invoke(['cc','-O2',str(root/'lrat-check.c'),'-o',str(root/'lrat-check')])
    verdict=invoke([str(root/'lrat-check'),str(cnf),str(root/'trim.lrat')]).decode()
    if 'c VERIFIED' not in verdict.splitlines():raise ValueError(verdict)
    template=read_template(root/'support/sibling.lean')
    lean=serial_rows(preamble(template,c)+make_data(root,c)+endmatter(template,c))
    info=check(c,root,lean)
    raw=lean.encode()
    assert hashlib.sha256(raw).hexdigest()==expected['source_sha256']
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==expected['source_git']
    out.mkdir(parents=True,exist_ok=True)
    (out/(c.problem+'.lean')).write_bytes(raw)
    print(json.dumps({'cnf_rows':n,'bytes':len(raw),'git':expected['source_git'],'c_lrat':verdict.splitlines()[1],**info}))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--git-dir',type=Path,action='append',default=[],help='Read immutable Git blobs locally before downloading any missing objects')
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args(); expected=json.loads((HERE/'inputs.json').read_text())
    with TemporaryDirectory() as tmp:
        root=Path(tmp).resolve()
        gather(expected['dependencies'],root,args.git_dir)
        replay(root,expected,args.output)
