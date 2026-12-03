"""Read-only source/dependency audit for the MO121687 root and its offline packaging."""
import ast
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

base = Path(__file__).resolve().parents[2]
workspace = base.parent
linter = workspace / 'lean-runtime/checker/tools/lint.py'
lint_text = linter.read_text()
tree = ast.parse(lint_text)
strip_node = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'strip_comments')
context = {'errors': []}
exec(compile(ast.Module(body=[strip_node], type_ignores=[]), str(linter), 'exec'), context)
strip_comments = context['strip_comments']
banned = ast.literal_eval(next(n.value for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'BANNED' for t in n.targets)))
modules = {}
for sub in ('full-lean', 'contraction-lean', 'uniform', 'root-lean', 'scalar-lean'):
    for f in (base/sub).glob('*.lean'):
        assert f.stem not in modules
        modules[f.stem] = f

def digest(data):
    return sha256(data).hexdigest()

def deps(name):
    seen = set()
    out = []
    def visit(mod):
        if mod in seen:
            return
        seen.add(mod)
        for imp in re.findall(r'^import (\S+)', modules[mod].read_text(), re.M):
            if not imp.startswith(('Mathlib','Lean.','Std.','Batteries.')):
                visit(imp)
        out.append(mod)
    for mod in name:
        visit(mod)
    return out

def scan(names):
    order = deps(names)
    hashes, global_options, algdefs, source_warnings, bad_tokens = {}, {}, {}, {}, {}
    foreign, occurrence, pnames = set(), defaultdict(list), defaultdict(list)
    count = raw = stripped = 0
    for name in order:
        f = modules[name]
        data = f.read_bytes()
        raw += len(data)
        hashes[name] = digest(data)
        code = strip_comments(data.decode())
        foreign.update(imp for imp in re.findall(r'^import (\S+)',code,re.M) if imp not in modules)
        code = '\n'.join(l.rstrip() for l in code.splitlines() if l.strip() and not re.match(r'^\s*(import |#print )', l))+'\n'
        stripped += len(code.encode())
        hits = sorted({m.group() for p in banned for m in re.finditer(p, code)})
        if hits:
            bad_tokens[name] = hits
        options = [l for l in code.splitlines() if l.startswith('set_option ') and not l.endswith(' in')]
        if options:
            global_options[name] = options
        helpers = re.findall(r'^\s*(?:noncomputable\s+)?(def|abbrev|structure|inductive|class|instance)\s+(\S+)',code,re.M)
        if helpers:
            algdefs[name] = [f'{a} {b}' for a,b in helpers]
        stack = []
        for line in code.splitlines():
            for delim in ('namespace','section','end'):
                if line == delim or line.startswith(delim+' '):
                    token = line[len(delim):].strip()
                    if delim == 'end' and stack: stack.pop()
                    elif delim != 'end': stack.append((delim,token))
                    break
            match = re.match(r'^(?:@\[[^\]]+\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([^ (:{\[]+)',line)
            if match:
                namespace = '.'.join(x for d,x in stack if d=='namespace' and x)
                fullname = namespace+'.'+match[2]
                occurrence[fullname].append(name)
                if 'private' in match[1]:
                    pnames[fullname].append(name)
        log = f.with_suffix('.log')
        if not log.exists():
            log = f.parent/'lean-dev'/(name+'.log')
        if log.exists():
            warnings = [line for line in log.read_text(errors='replace').splitlines() if ': warning:' in line]
            if warnings:
                source_warnings[name]=len(warnings)
    stripped += sum(len(f'import {n}\n'.encode()) for n in sorted(foreign))
    return {'modules':len(order),'raw_bytes':raw,'stripped_body_plus_foreign_imports_bytes':stripped,
            'topological_order':order,'source_sha256':hashes,'foreign_imports':sorted(foreign),
            'forbidden_global_options':global_options,'helpers_ineligible_in_reductions':algdefs,
            'poststrip_forbidden_tokens':bad_tokens,'name_collisions':{k:v for k,v in occurrence.items() if len(v)>1},
            'standalone_log_warning_counts':source_warnings}

record = json.loads((workspace/'intake/mo121687-current.json').read_text())
reg_type = record['lean'].split('theorem main :',1)[1].strip()
r1=(modules['R1Reduction']).read_text()
loc_type=r1.split('def RootStatement : Prop :=',1)[1].split('\ntheorem main :',1)[0].strip()
git_statement = subprocess.check_output(['git','-C',str(linter.parents[1]),'show','HEAD:statements/mo-121687.lean'])
git_type=git_statement.decode().split('theorem main :',1)[1].split(' := by',1)[0].strip()
assert git_type == reg_type == loc_type
old=(workspace/'intake/mo-121687.R1.lean').read_text()
old_h = old[old.index('/-!'):old.index('theorem main :')]
loc_h = r1[r1.index('/-!'):r1.index('def RootStatement : Prop :=')]
assert old_h == loc_h
old_p = old[old.index(':= by\n  classical\n  intro hround'):].strip()
loc_p = r1[r1.index(':= by\n  classical\n  intro hround'):r1.rfind('namespace MO121687.Full')].strip()
assert old_p == loc_p
targets = {
    'root_three': ['RootSplit'],
    'root_two_union': ['RootSplit','InfiniteMiddle'],
    'infinite_certificate': ['InfiniteMiddle'],
    'root_endpoint_infinite_union': ['RootSplit','InfiniteMiddle','EndpointBridge'],
    'endpoint_numbers_5_to_39': ['ThreeRows'+str(n) for n in range(5,40)]+['ThreeRepresentation'+str(n) for n in range(5,40)],
    'finite_low_groups_2_to_14': ['FiniteGroup'+str(g) for g in range(2,15)],
    'finite_coverage': ['FiniteCoverageGlue'],
}
roots={k:scan(v) for k,v in targets.items()}
sources=[workspace/'intake/mo121687-current.json',workspace/'intake/mo-121687.R1.lean',linter,workspace/'lean-runtime/checker/tools/check.sh',workspace/'lean-runtime/checker/tools/large_proofs.txt']
out={'inputs_sha256':{str(f.relative_to(workspace)):digest(f.read_bytes()) for f in sources},
     'root_type_literal_eq':True,'r1_before_main_except_imports_byte_eq':True,'r1_main_proof_body_byte_eq':True,
     'official_statement_blob_sha256':digest(git_statement),'type_sha256':digest(reg_type.encode()),'transitive_closures':roots}
assert not context['errors'], context['errors']
dst=base/'contraction-lean'/'root-split-review.json'
dst.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
for k,s in roots.items():
    print(k, s['modules'], s['raw_bytes'],s['stripped_body_plus_foreign_imports_bytes'],s['name_collisions'],s['poststrip_forbidden_tokens'])
