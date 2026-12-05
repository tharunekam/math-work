"""Reproduce W125's exact H2 specialization against the accepted H1 source."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import urllib.request

UPSTREAM = 'bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5'
BASE = f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{UPSTREAM}/'
HASHES = {
    'statements/oeis-a087597.lean': 'e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c',
    'proofs/oeis-a087597.R1.H1.lean': 'd9eb4e771478516b164127a40da09aea1e593a9abcb09ce32db455f4a11fd3d4',
    'reductions/oeis-a087597.R1.lean': 'bcc69fad1b6ec1cf7ce35b00098c6cc48e1f6e9f8035032e196a4a8409a8d6e0',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    packet = Path(__file__).resolve().parent
    formal, results = map(lambda s:Path(s).resolve(), sys.argv[1:])
    src = results/'canonical'; src.mkdir(exist_ok=True)
    for filename, expected in HASHES.items():
        path=src/Path(filename).name
        with urllib.request.urlopen(BASE+filename, timeout=90) as response:
            path.write_bytes(response.read())
        assert digest(path)==expected, filename
    subprocess.run([sys.executable,'-I',str(packet/'build_canonical.py'),str(src/'oeis-a087597.R1.H1.lean'),str(formal/'BoundH2.lean')],check=True)
    subprocess.run([sys.executable,'-I',str(packet/'verify_h2_binding.py'),str(src/'oeis-a087597.R1.lean'),str(src/'oeis-a087597.R1.H1.lean')],check=True)
    (formal/'OMAStatements').mkdir(exist_ok=True)
    shutil.copyfile(src/'oeis-a087597.lean',formal/'OMAStatements/S_oeis_a087597.lean')
    for module in ['ConstantUpper','CanonicalDescent']:
        shutil.copyfile(packet/(module+'.lean'),formal/(module+'.lean'))
    metadata=[]
    for module in ['OMAStatements/S_oeis_a087597','ConstantUpper','CanonicalDescent','BoundH2']:
        source=formal/(module+'.lean'); olean=Path('.lake/build/lib/lean')/(module+'.olean'); (formal/olean.parent).mkdir(parents=True,exist_ok=True)
        if not module.startswith('OMAStatements/'):
            if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source.read_text()):
                raise ValueError('Forbidden proof escape in '+module)
        cmd=['lake','env','lean','-j2','-o',str(olean),module+'.lean']
        proc=subprocess.run(cmd,cwd=formal,capture_output=True,text=True)
        log=proc.stdout+proc.stderr
        (results/(Path(module).name+'.log')).write_text(log)
        print(log,flush=True)
        metadata.append({'module':module,'source_sha256':digest(source),'command':cmd,'exit_code':proc.returncode})
        (results/'compile.json').write_text(json.dumps(metadata,indent=2)+'\n')
        if proc.returncode: raise SystemExit(proc.returncode)
        if not module.startswith('OMAStatements/'):
            if 'warning:' in log or 'error:' in log: raise ValueError('Unexpected warning in '+module)
            for ax in re.findall(r'depends on axioms: \[([^\]]*)\]',log):
                if not set(ax.split(', ')) <= {'propext','Quot.sound','Classical.choice'}: raise ValueError(ax)
    if "'A087597BlockWords.no_constant_upper_data' depends on axioms:" not in log:
        raise ValueError('Final theorem missing from audited output')

if __name__ == '__main__':
    main()
