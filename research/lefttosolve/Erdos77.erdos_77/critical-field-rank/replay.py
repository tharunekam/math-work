"""Rebuild the finite Ramsey and field-rank theorems with the pinned stock compiler."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(raw):
    axioms, errors = {}, []
    for line in raw.splitlines():
        if not line.startswith(b'{'):
            if line.strip():
                errors.append(line.decode('utf8', 'replace'))
            continue
        event = json.loads(line)
        message = event.get('data', '')
        if event.get('severity') in {'warning', 'error'}:
            errors.append(message)
        match = re.fullmatch(r"'(.+?)' depends on axioms: \[(.*?)\]", message, re.S)
        empty = re.fullmatch(r"'(.+?)' does not depend on any axioms", message)
        if match:
            axioms[match[1]] = [a.strip() for a in match[2].split(',') if a.strip()]
        elif empty:
            axioms[empty[1]] = []
    return axioms, errors


def main(args):
    receipt = json.loads((HERE/'native/receipt.json').read_text(encoding='utf8'))
    old_logs = json.loads((HERE/'native/stdout.json').read_text(encoding='utf8'))
    work = args.work.resolve()
    stage, objects, logs = (work/n for n in ('sources','objects','logs'))
    for directory in (stage,objects,logs):
        directory.mkdir(parents=True, exist_ok=True)
    for source in (HERE/'lean').glob('*.lean'):
        shutil.copyfile(source, stage/source.name)
    subprocess.run([sys.executable, '-I', str(HERE/'prepare_inputs.py'), str(args.external),
                    str(args.prior), str(stage)], check=True)
    for name in receipt['modules']:
        if name.startswith('FormalConjecturesForMathlib.'):
            relative = Path(*name.split('.')).with_suffix('.lean')
            target = stage/relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(args.formal/relative, target)
    version = subprocess.check_output([args.lean,'--version'],text=True).strip()
    if receipt['lean_commit'] not in version:
        raise ValueError(f'Unexpected compiler: {version}')
    env = dict(os.environ)
    base = None
    if args.public_setup:
        base = json.loads(args.public_setup.read_text())
        base['importArts'] = {n:v for n,v in base['importArts'].items()
            if n not in receipt['modules'] and not n.startswith(('Ramsey','Erdos'))}
        env['LEAN_PATH'] = str(objects)
    else:
        paths = subprocess.check_output(['lake','env',sys.executable,'-c',
            "import os;print(os.environ['LEAN_PATH'])"], cwd=args.formal,text=True).strip()
        env['LEAN_PATH'] = str(objects)+os.pathsep+paths
    fresh_file = work/'verdict.json'
    fresh = json.loads(fresh_file.read_text())['modules'] if fresh_file.exists() else {}
    complete = set()
    pending = dict(receipt['modules'])
    while pending:
        progressed = False
        for name, prior in list(pending.items()):
            relative = Path(*name.split('.'))
            src = stage/relative.with_suffix('.lean')
            data = src.read_bytes()
            text = data.decode()
            deps = re.findall(r'^(?:(?:public|private) )?import (\S+)',text,re.M)
            if any(dep in pending for dep in deps):
                continue
            progressed = True
            del pending[name]
            expected = re.findall(r'^#print axioms (\S+)\s*$',text,re.M)
            old = old_logs[name].encode()
            recorded_axioms, old_errors = audit(old)
            if (digest(data)!=prior['source_sha256'] or digest(old)!=prior['stdout_sha256']
                    or prior['exit']!=0 or old_errors or set(expected)!=set(recorded_axioms)
                    or recorded_axioms!=prior['axioms'] or any(set(ax)-ALLOWED for ax in recorded_axioms.values())):
                raise ValueError(f'Archived verification mismatch for {name}')
            obj = objects/relative.with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            log = logs/(name+'.log')
            saved = fresh.get(name,{})
            reusable = (saved.get('accepted') and saved.get('source_sha256')==digest(data)
                and log.is_file() and digest(log.read_bytes())==saved['stdout_sha256']
                and obj.is_file() and digest(obj.read_bytes())==saved['olean_sha256'])
            if not reusable:
                cmd = [args.lean,'-j1','-DElab.async=false','-DwarningAsError=true','--json']
                if args.memory:
                    cmd.append('-M'+str(args.memory))
                if base is not None:
                    setup=work/(name+'.setup.json')
                    base.update(name=name,isModule=True)
                    setup.write_text(json.dumps(base))
                    cmd.append('--setup='+str(setup))
                cmd += ['--root='+str(stage),'-o',str(obj),str(src)]
                start=time.monotonic()
                check=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                log.write_bytes(check.stdout)
                axioms, errors = audit(check.stdout)
                good = (check.returncode==0 and obj.is_file() and not errors and axioms==recorded_axioms
                    and all(set(v)<=ALLOWED for v in axioms.values()))
                fresh[name] = {'accepted':good,'command':cmd,'exit':check.returncode,'source_sha256':digest(data),
                    'stdout_sha256':digest(check.stdout),'olean_sha256':digest(obj.read_bytes()) if good else None,
                    'seconds':round(time.monotonic()-start,3),'axioms':axioms,'diagnostics':errors}
                report={'lean':version,'source_commit':os.environ.get('SOURCE_SHA') or os.environ.get('GITHUB_SHA'),'modules':fresh}
                fresh_file.write_text(json.dumps(report,indent=2)+'\n')
                print(name, check.returncode, len(axioms), json.dumps(errors,ensure_ascii=True), flush=True)
                if not good:
                    return 1
            if base is not None:
                base['importArts'][name]=[[str(obj)],[str(f) for f in (obj.with_suffix('.ir.sig'),obj.with_suffix('.ir')) if f.is_file()]]
            complete.add(name)
        if not progressed:
            raise ValueError(f'Cyclic module dependencies: {list(pending)}')
    print(len(complete),'modules;',sum(len(fresh[n]['axioms']) for n in complete),'named axiom audits',flush=True)
    return 0


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--formal',type=Path,required=True)
    parser.add_argument('--external',type=Path,required=True)
    parser.add_argument('--prior',type=Path,required=True)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--public-setup',type=Path)
    parser.add_argument('--memory',type=int)
    sys.exit(main(parser.parse_args()))
