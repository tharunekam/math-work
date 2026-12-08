"""Compose the eight registered midpoint reductions and their fourteen checked Lean proofs."""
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

PROBLEM = 'arxiv-2609.07551'
STATEMENT = 'OMAStatements.S_arxiv_2609_07551'
GOAL = 'OMA.S_arxiv_2609_07551.main'
REPAIRED = 'proofs/arxiv-2609.07551.R1.H2.R1.H1.R1.H4.R1.H2.lean'
MANIFEST_HASH = '805db100f1807083e0a44ac0ee239ee3f387ab12230303946f0481f395eecd0d'
ROOT_BLOB = 'e7ce661d79053557b2c5fc5dfc5137a9b8785100'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def source_path(build, module):
    return build.joinpath(*module.split('.')).with_suffix('.lean')

def write_module(build, module, data):
    out = source_path(build, module)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(data)

def reduction_module(file):
    return 'OMAReductions.R_' + re.sub(r'[^a-zA-Z0-9]', '_', Path(file).stem)

def prepare(args):
    build = args.build
    build.mkdir(parents=True, exist_ok=True)
    manifest_data = (args.original/'registered-proof-tree.json').read_bytes()
    assert hashlib.sha256(manifest_data).hexdigest() == MANIFEST_HASH
    manifest = json.loads(manifest_data)
    nodes = json.loads(args.tree.read_bytes())['nodes']
    assert set(nodes) == {r['path'] for r in manifest['files']}
    original = args.statement.read_bytes()
    assert git_blob(original) == ROOT_BLOB and hashlib.sha256(original).hexdigest() == manifest['catalog_sha256']
    write_module(build, STATEMENT, original)
    leaves = {}
    reductions = {}
    inputs = {}
    for row in sorted(manifest['files'], key=lambda r:r['path']):
        path = row['path']
        raw = (args.original/Path(path).name).read_bytes()
        assert git_blob(raw) == row['git_blob'] and hashlib.sha256(raw).hexdigest() == row['sha256']
        if path == REPAIRED:
            raw = args.repaired.read_bytes()
        n = nodes[path]
        assert n['verdict'] == 'accepted' and git_blob(raw) == n['source_blob'] and len(raw) <= 524288
        inputs[path] = {'git_blob':git_blob(raw),'source_sha256':hashlib.sha256(raw).hexdigest()}
        if path.startswith('reductions/'):
            module = reduction_module(path)
            write_module(build, module, raw)
            reductions[path] = module
            continue
        assert path.startswith('proofs/') and not n['children']
        # The standalone submissions all declare OMA.solution, and share helper names.
        # A surrounding namespace leaves every original proof byte and import in place.
        header = re.match(rb'\A(?:import [^\n]+\n)+', raw)
        assert header and len(re.findall(rb'(?m)^import ',raw)) == header.group().count(b'import ')
        module = f'MidpointLeaf{len(leaves)+1:02d}'
        owner = 'Assembled' + module
        wrapped = header.group() + f'\nnamespace {owner}\n'.encode() + raw[header.end():]
        name = owner + '.OMA.solution'
        wrapped += f'\nend {owner}\n\n#print axioms {name}\n'.encode()
        write_module(build, module, wrapped)
        leaves[path] = (module, name)
    assert len(leaves) == 14 and len(reductions) == 8
    roots = [p for p in nodes if nodes[p]['target'] == 'type_of% @' + GOAL]
    assert roots == ['reductions/'+PROBLEM+'.R1.lean']
    root = roots[0]
    lines = [f'import {module}' for module, _ in leaves.values()]
    lines += ['', 'namespace MidpointRigidity', '']
    names = {p:name for p, (_,name) in leaves.items()}
    for path in sorted(reductions, key=lambda p: (-p.count('.'),p)):
        node = nodes[path]
        parent = node['theorem'].removesuffix('.main')
        by_type = {nodes[c]['target']:c for c in node['children']}
        ordered = [by_type[f'{parent}.H{i}'] for i in range(1, int(node['hypotheses'])+1)]
        assert len(ordered) == len(node['children']) and all(c in names for c in ordered)
        name = 'euclidean_midpoint_rigidity' if path == root else 'assemble_' + parent.split('_07551_')[1]
        lines += [f'theorem {name} : {node["target"]} :=',
                  '  ' + node['theorem'] + ' ' + ' '.join(names[c] for c in ordered), '']
        names[path] = name
    final = 'MidpointRigidity.euclidean_midpoint_rigidity'
    lines += ['end MidpointRigidity', '', '#print axioms '+final, '']
    write_module(build, 'MidpointRigidity', '\n'.join(lines).encode())
    # Build the registered statement and reductions in increasing dependency depth.
    modules = [STATEMENT] + [reductions[p] for p in sorted(reductions,key=lambda p:(p.count('.'),p))]
    # Start with the smallest proof to exercise namespace isolation before long leaves.
    modules += [leaves[p][0] for p in sorted(leaves,key=lambda p:source_path(build,leaves[p][0]).stat().st_size)]
    modules.append('MidpointRigidity')
    return modules, inputs, final

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('original','repaired','tree','statement','build'):
        ap.add_argument('--'+key,type=Path,required=True)
    ap.add_argument('--formal',type=Path)
    ap.add_argument('--plan-only',action='store_true')
    args = ap.parse_args()
    args.build = args.build.resolve()
    modules, inputs, final = prepare(args)
    logs = args.build/'checks'
    logs.mkdir(exist_ok=True)
    plan = {'modules':modules,'canonical_statement_blob':ROOT_BLOB,'registered_inputs':inputs,
            'source_manifest_sha256':MANIFEST_HASH,'tree_sha256':hashlib.sha256(args.tree.read_bytes()).hexdigest(),
            'terminal_source_sha256':hashlib.sha256(source_path(args.build,'MidpointRigidity').read_bytes()).hexdigest()}
    (logs/'assembly-plan.json').write_text(json.dumps(plan, indent=2)+'\n',encoding='utf-8')
    if args.plan_only:
        print(f'{len(inputs)} registered files; {len(modules)} modules; {final}')
        return
    formal = args.formal.resolve()
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip() == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip() == '0df444a360eaa60ab8c11dca51a86af692955474'
    lean = shutil.which('lean')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    lib = subprocess.check_output(['lake','env',sys.executable,'-c','import os; print(os.environ["LEAN_PATH"])'],cwd=formal,text=True).strip()
    search = os.pathsep.join([str(args.build)]+[str((formal/p).resolve()) for p in lib.split(os.pathsep) if p])
    env = dict(os.environ, LEAN_PATH=search)
    checks = []
    for module in modules:
        source = source_path(args.build,module)
        rel = source.relative_to(args.build)
        cmd = [lean,'-j2','-M7500','-o',str(rel.with_suffix('.olean')),str(rel)]
        before = time.monotonic()
        cp = subprocess.run(cmd,cwd=args.build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (logs/(module+'.log')).write_bytes(cp.stdout)
        stdout = cp.stdout.decode('utf-8',errors='replace')
        audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",stdout)
        check = {'module':module,'command':cmd,'exit_code':cp.returncode,'seconds':round(time.monotonic()-before,3),
                 'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'audits':audits}
        (logs/(module+'.json')).write_text(json.dumps(check,indent=2)+'\n',encoding='utf-8')
        print(module,cp.returncode,check['seconds'],flush=True)
        if cp.returncode:
            print('\n'.join(x for x in stdout.splitlines() if 'error:' in x)[:6000],flush=True)
            raise SystemExit(cp.returncode)
        if module.startswith('MidpointLeaf') or module == 'MidpointRigidity':
            expected = final if module == 'MidpointRigidity' else 'Assembled'+module+'.OMA.solution'
            assert any(name == expected for name,_ in audits), expected
            for _, names in audits:
                assert set(names.split(', ')) <= STANDARD, names
        checks.append(check)
    receipt = dict(plan,lean=version,exit_code=0,checks=checks,terminal=final,stdout=stdout)
    (logs/'complete.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
    print(stdout,flush=True)

if __name__ == '__main__':
    main()
