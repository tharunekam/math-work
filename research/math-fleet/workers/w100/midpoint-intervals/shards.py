"""Replay independent rational verification conditions without scratch outputs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time


def goals(directory):
    text = (directory/'SignedIntegrals.lean').read_text()
    prelude = text[:text.index('theorem signed_integral_2 ')]
    for degree in range(2, 7):
        for sign in ['false', 'true']:
            name = f'integral{degree}_{sign}'
            theorem = (f'theorem {name} : dirichlet (force{degree} {sign}) = path{degree} {sign} := '
                       f'by decide +kernel\n#print axioms {name}\n'
                       'end DirichletTables\nend EuclideanMidpointRigidity.Jet\n')
            yield name, prelude+theorem
    for n in range(1, 10):
        text = (directory/f'SignCase{n}.lean').read_text()
        prelude = text[:text.index('theorem sign_check0 ')]
        for number, statement in re.findall(r'theorem sign_check(\d+) : (.*) := by decide \+kernel',text):
            name = f'sign{n}_{number}'
            theorem = (f'theorem {name} : {statement} := by decide +kernel\n'
                       f'#print axioms {name}\nend SpectralAudit\n')
            yield name, prelude+theorem


def check(lean, name, source):
    start = time.monotonic()
    try:
        process = subprocess.run([lean,'-j1','--stdin'],text=True,input=source,
                                 capture_output=True,timeout=300,check=False)
        log = process.stdout+process.stderr
        code = process.returncode
    except subprocess.TimeoutExpired:
        log = 'individual certificate timed out'
        code = 124
    flat = ' '.join(log.split())
    good = code==0 and flat.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]')
    return {'name':name,'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
            'exit':code,'ok':good,'seconds':round(time.monotonic()-start,1),'output':flat[:1000]}


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean')
    parser.add_argument('directory',type=Path)
    parser.add_argument('--select',default='.*',help='Regular expression on certificate names')
    args = parser.parse_args()
    errors=0
    for name, source in goals(args.directory):
        if re.fullmatch(args.select,name):
            row=check(args.lean,name,source)
            errors+=not row['ok']
            print(json.dumps(row),flush=True)
    raise SystemExit(int(errors>0))
