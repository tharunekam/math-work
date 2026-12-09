#!/usr/bin/env python3
"""Stage exactly the manifest-bound Lean sources and an explicit axiom audit."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

source, manifest_path, formal, results = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_text())
target = {'proposition':'A382837Density.DensityExists','statement_module':'TotientDensityTarget','statement_sha256':'a8739abe3cd3dcec94717733a9cbbf1b16dd4275e01fc3ec4b62b6aeb51d2adf','full_theorem':'A382837Density.density_exists'}
base = source.parent.parent
prior_manifest_path = base / 'checker' / 'manifest.json'
prior_bytes = prior_manifest_path.read_bytes()
if hashlib.sha256(prior_bytes).hexdigest() != '0722543fd497d7c738db4b218740b39df7516955905fb542e0fb21a8691a3faf':
    raise SystemExit('Previously verified dependency manifest changed')
prior = json.loads(prior_bytes)
expected_deps = [dict(m, role='checked_median_dependency') for m in prior['modules']]
positive_target = {'declaration': 'A382837Density.positive_density_exists', 'proposition_lean': '∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)'}
if manifest.get('source_faithful_positive_target') != positive_target:
    raise SystemExit('Unconditional positive-density target binding mismatch')
if (manifest.get('kind') != 'complete_density_target_development' or manifest.get('density_target') != target
        or manifest.get('dependency_type_guard') != prior['full_target']
        or manifest.get('verified_dependencies_manifest_sha256') != hashlib.sha256(prior_bytes).hexdigest()
        or manifest['modules'][:len(expected_deps)] != expected_deps
        or manifest['declarations'][:len(prior['declarations'])] != prior['declarations']):
    raise SystemExit('Complete density target or median dependency binding mismatch')
if hashlib.sha256((source/'TotientDensityTarget.lean').read_bytes()).hexdigest() != target['statement_sha256']:
    raise SystemExit('The original density statement changed')
seen = {'Mathlib'}
new_declarations = []
results.mkdir(parents=True, exist_ok=True)
names = []
for entry in manifest['modules']:
    name = entry['name']
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name) or name in names:
        raise SystemExit('Invalid or repeated module')
    names.append(name)
    source_dir = base/'lean' if len(names) <= len(expected_deps) else source
    if source_dir == source and entry.get('role') != 'density_development':
        raise SystemExit('Unrecognized source role')
    data = (source_dir / (name + '.lean')).read_bytes()
    text = data.decode('utf-8')
    if not set(re.findall(r'^import (.+)$', text, re.M)) <= seen:
        raise SystemExit('Non-topological import in ' + name)
    seen.add(name)
    if source_dir == source:
        if re.findall(r'^namespace (.+)$', text, re.M) != ['A382837Density']:
            raise SystemExit('Unexpected research namespace')
        public_names = re.findall(r"^(?:noncomputable )?(?:def|theorem|lemma|abbrev|structure) ([\w.']+)", text, re.M)
        new_declarations += ['A382837Density.' + n for n in public_names]
    if hashlib.sha256(data).hexdigest() != entry['sha256']:
        raise SystemExit('Source digest mismatch: ' + name)
    (formal / (name + '.lean')).write_bytes(data)
    (results / (name + '.lean')).write_bytes(data)
declarations = manifest['declarations']
if declarations != prior['declarations'] + new_declarations:
    raise SystemExit('New public declaration coverage mismatch')
if len(declarations) != len(set(declarations)):
    raise SystemExit('Repeated declaration')
lines = ['import ' + name for name in names] + ['']
audit_lines = {}
for declaration in declarations:
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', declaration):
        raise SystemExit('Invalid declaration')
    lines.append('#check ' + declaration)
    lines.append('#print axioms ' + declaration)
    audit_lines[declaration] = len(lines)
lines += ['', 'example : A071324.MedianConjecture := A071324.median', 'example : A382837Density.DensityExists := A382837Density.density_exists', 'example : ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d) := A382837Density.positive_density_exists']
data = ('\n'.join(lines) + '\n').encode()
(formal / 'DivisorDensityAudit.lean').write_bytes(data)
(results / 'DivisorDensityAudit.lean').write_bytes(data)
(results / 'audit-lines.json').write_text(json.dumps(audit_lines, indent=2) + '\n')
shutil.copyfile(manifest_path, results / 'manifest.json')
