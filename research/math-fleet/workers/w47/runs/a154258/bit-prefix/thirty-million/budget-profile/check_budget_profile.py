"""Replay the two intermediate Fibonacci budget plateaus against archived primality masks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from make_segments import shift_rows
from stock_replay import read_imports


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(args):
    build, public = args.build.resolve(), args.public.resolve()
    build.mkdir(parents=True, exist_ok=True)
    receipts = build / 'receipts'
    receipts.mkdir(exist_ok=True)
    version = subprocess.check_output([args.lean, '--version'], text=True).strip()
    search = [build, public, args.base.resolve(), args.core.resolve()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)))

    def compile(module, source):
        path = build / (module + '.lean')
        path.write_text(source, encoding='utf-8')
        output = build / (module + '.olean')
        log = receipts / (module + '.json')
        parents = {}
        for dep in read_imports(source):
            if dep.startswith('Init.'):
                continue
            obj = next(d/(dep+'.olean') for d in search if (d/(dep+'.olean')).is_file())
            parents[dep] = digest(obj)
        if log.is_file() and output.is_file():
            cached = json.loads(log.read_bytes())
            if (cached['source_sha256'] == digest(path) and cached['dependencies'] == parents
                    and cached['exit_code'] == 0 and cached['olean_sha256'] == digest(output)
                    and cached['lean'] == version):
                return
        cmd = [str(args.lean), '-j1', '-M900', '-DwarningAsError=true', '-o', output.name, path.name]
        start = time.monotonic()
        while True:
            p = subprocess.run(cmd, cwd=build, env=env, capture_output=True, text=True)
            if p.returncode != -9:
                break
            time.sleep(8)
        stdout = p.stdout + p.stderr
        if p.returncode:
            raise RuntimeError((module, p.returncode, stdout))
        expected = set(re.findall(r'^#print axioms (\w+)', source, re.M))
        reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", stdout)
        assert expected == {s.rsplit('.',1)[-1] for s,_ in reports} and expected, module
        assert all(set(re.findall(r'[\w.]+', deps)) <= {'propext','Quot.sound','Classical.choice'} for _,deps in reports)
        evidence = dict(module=module, command=cmd, lean=version, lean_path=env['LEAN_PATH'],
                        source_sha256=digest(path), olean_sha256=digest(output), dependencies=parents,
                        seconds=round(time.monotonic()-start,3), exit_code=p.returncode, stdout=stdout)
        log.write_text(json.dumps(evidence, indent=2)+'\n', encoding='utf-8')
        print(module, evidence['seconds'], flush=True)

    compile('CoreBudgetWindow', (Path(__file__).parent/'CoreBudgetWindow.lean').read_text())
    namespace = 'A154258.SegmentedPrimeCover'
    header = f'\npublic section\nnamespace {namespace}\n'
    tail = f'end {namespace}\n'
    def combine(group):
        if len(group) == 1:
            return group[0][2]
        mid = len(group)//2
        return f'(join_core_range (b := {group[mid-1][1]}) {combine(group[:mid])} {combine(group[mid:])})'

    for first,last,cap in [(4004001,10364107,121397),(10364108,17582215,188497)]:
        rows = [row for row in shift_rows() if row[0] <= cap]
        menu = f'ProfileMenu{cap}'
        name = f'menu{cap}'
        src = 'module\npublic import CoreBudgetWindow\n\n@[expose] public section\nnamespace '+namespace+'\n'
        src += f'def {name} : List (Nat × Nat × Nat) := [\n' + ',\n'.join('  (%d,%d,%d)' % row for row in rows) + ']\n'
        src += f'theorem valid{cap} : rowBudget {cap} {name} = true := by decide +kernel\n#print axioms valid{cap}\n'+tail
        compile(menu, src)
        slices = []
        for stem in range(4004001, last+1, 100000):
            a,b = max(stem,first),min(stem+99999,last)
            if a>b:
                continue
            data = json.loads((args.archived / f'{stem}.json').read_text())['interval']
            o,w,q = (data[k] for k in ('origin','width','qs'))
            module,fact = f'ProfileSlice{a}To{b}',f'profile_{a}_{b}'
            src = f'module\npublic import CoreBudgetWindow\nimport {menu}\nimport Checked{stem}\n' + header
            src += f'set_option maxRecDepth 32768\nset_option maxHeartbeats 0\nopen B{stem} in\n'
            src += f'theorem {fact} : CoreRange {cap} {a} {b} := by\n  intro n lo hi\n'
            src += f'  exact core_from_window (o := {o}) (l := {a-o}) (r := {b-o}) (width := {w}) (qs := {q})\n'
            src += f'    (flags := B{stem}.flags) (by decide) (by decide) (by decide) B{stem}.prime_bits valid{cap}\n'
            src += f'    (by decide +kernel) lo hi\n#print axioms {fact}\n'+tail
            compile(module,src)
            slices.append((a,b,fact,module))
        while len(slices)>1:
            groups = []
            for offset in range(0,len(slices),8):
                group = slices[offset:offset+8]
                if len(group)==1:
                    groups.extend(group)
                    continue
                a,b = group[0][0],group[-1][1]
                module,fact = f'ProfileJoin{a}To{b}',f'profile_join_{a}_{b}'
                src = 'module\npublic import CoreBudgetWindow\n' + ''.join(f'import {r[3]}\n' for r in group) + header
                src += f'theorem {fact} : CoreRange {cap} {a} {b} :=\n  {combine(group)}\n#print axioms {fact}\n'+tail
                compile(module,src)
                groups.append((a,b,fact,module))
            slices=groups
        print('TERMINAL',slices[0], flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ['build','public','base','core','lean','archived']:
        cli.add_argument('--'+key,required=True,type=Path)
    check(cli.parse_args())
