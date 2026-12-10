"""Bind the exact E601 repair and original 195-source staging graph; not a Lean check."""
from pathlib import Path
import ast
import hashlib
import json
import re
import subprocess

workspace = Path(__file__).resolve().parents[3]
base = workspace / 'audit2330/e601-b239'
repairs, integ, stage = (base / n for n in ['lean-repairs', 'integration', 'stage-original'])
manifest = json.loads((repairs / 'manifest.json').read_text())
assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=workspace / 'work601-pr', text=True).strip() == manifest['base_head']
texts = {p.stem: p.read_text() for p in stage.glob('*.lean')}
for f in manifest['files']:
    name = f['module'] + '.lean'
    old, new = (stage / name).read_bytes(), (repairs / name).read_bytes()
    assert hashlib.sha256(old).hexdigest() == f['original_sha256']
    assert hashlib.sha256(new).hexdigest() == f['candidate_sha256']
    source = old.decode()
    if f['module'] in ['ShortComponentReduction', 'CountablePointPartitions']:
        first, second, rest = source.split('\n', 2)
        assert new.decode() == first + '\n' + second + '\nimport LocallyCountableOrdinals\n' + rest
    else:
        assert source.count(':= InvImage.wf key wellFounded_lt') == 1
        assert new.decode() == source.replace(':= InvImage.wf key wellFounded_lt', ':= ⟨InvImage.wf key wellFounded_lt⟩')
    texts[f['module']] = new.decode()
    (integ / name).write_bytes(new)

checker = (workspace / 'audit2330/e601-selection/check.py').read_text()
node = next(n for n in ast.parse(checker).body if isinstance(n, ast.FunctionDef) and n.name == 'lean_source_text')
scope = {}
exec(compile(ast.Module(body=[node], type_ignores=[]), '<unchanged scanner>', 'exec'), scope)
clean = {k: scope['lean_source_text'](v) for k, v in texts.items()}
for k, v in clean.items():
    assert re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', v) is None, k
imports = {k: re.findall(r'^(?:public\s+)?import\s+(\S+)', v, re.M) for k, v in clean.items()}
external = {'Mathlib', 'Init', 'CanonicalEHM', 'FormalConjectures.ErdosProblems.«601»'}
missing = sorted({i for ds in imports.values() for i in ds if i not in clean and not i.startswith(('Mathlib.', 'Init.')) and i not in external})
assert not missing, missing
workflow = (integ / 'workflow-candidate.yml').read_text()
root_line = next(l.strip() for l in workflow.splitlines() if l.strip().startswith('python3 -I -u evidence/'))
roots = root_line.split('check.py ', 1)[1].split()
seen, active, order = set(), set(), []

def visit(name):
    if name in seen:
        return
    assert name not in active, ('cycle', name)
    active.add(name)
    for dep in imports[name]:
        if dep in clean:
            visit(dep)
    active.remove(name)
    seen.add(name)
    order.append(name)

for root in roots:
    visit(root)
assert len(seen) == len(texts) == 195, (len(seen), set(clean) - seen)
digest = lambda raw: hashlib.sha256(raw).hexdigest()
blob = lambda raw: hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
(integ / 'sources.sha256').write_text(''.join(digest(texts[k].encode()) + '  ' + k + '.lean\n' for k in sorted(texts)))
prefix = 'research/lefttosolve/erdos-601/ordinal-quotients-and-intervals/'
files = {prefix + f['module'] + '.lean': texts[f['module']] for f in manifest['files']}
files[prefix + 'sources.sha256'] = (integ / 'sources.sha256').read_text()
files['.github/workflows/erdos601-ordinal-quotients-and-intervals.yml'] = workflow
result = dict(session='sess-20261209-2331-b239', source_base=manifest['base_head'], staged_sources=len(texts), build_roots=len(roots), reachable_modules=len(seen), missing_local_imports=missing, import_graph_acyclic=True, unchanged_comment_aware_source_scan='passed', change_classification='five exact minimal Lean repairs; one unchanged omitted source added to workflow and hash manifest', check_py_git_blob=blob(checker.encode()), check_py_changed=False, toolchain_changes=False, theorem_signature_changes=False, formal_conjectures='9097e2f90e66d2f6244209cb1c07f7120d17ec53', mathlib='0df444a360eaa60ab8c11dca51a86af692955474', native_verification='PENDING', module_build_order=order, build_root_names=roots, files=[dict(path=p, sha256=digest(s.encode()), git_blob=blob(s.encode()), bytes=len(s.encode())) for p, s in files.items()])
(integ / 'preflight.json').write_text(json.dumps(result, indent=2) + '\n')
(integ / 'candidate-files.json').write_text(json.dumps(files, ensure_ascii=False))
print(json.dumps({k: v for k, v in result.items() if k not in ['files', 'module_build_order', 'build_root_names']}, indent=2))
