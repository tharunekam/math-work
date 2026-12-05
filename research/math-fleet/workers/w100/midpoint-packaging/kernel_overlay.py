"""Prune the native kernel's Jones dependencies on the catalog source tree.

The native trace starts at Jones's rigidity theorem. The catalog adapter adds
the canonical Green boundary-value problem. Keep that whole import cone, along
with each source file changed for the catalog compiler or rational compression.
Only untouched, identically hashed source files receive native source ranges.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re

IMPORT = re.compile(r'^(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)', re.M)
PREFIX = 'EuclideanMidpointRigidity.'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def module_file(root, name):
    return root / (name.replace('.', '/') + '.lean')


def bridge_modules(source, packet):
    required = set()
    pending = ['JonesAdapter', 'BridgeCore']
    while pending:
        name = pending.pop()
        if name in required:
            continue
        required.add(name)
        if name.startswith(PREFIX):
            text = module_file(source, name).read_text()
        else:
            text = (packet / (name + '.lean')).read_text()
        for dep in IMPORT.findall(text):
            if dep.startswith(PREFIX) or (packet / (dep + '.lean')).is_file():
                pending.append(dep)
    return {name for name in required if name.startswith(PREFIX)}


def assemble(native, catalog, packet, ranges, output):
    if output.exists():
        raise ValueError('Choose a fresh output directory')
    spec = importlib.util.spec_from_file_location('jones_kernel_prune', packet/'prune_jones.py')
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    output.mkdir(parents=True)
    api.prune(native, ranges, output)
    keep_bridge = bridge_modules(native, packet)
    entries = json.loads((output/'pruning.json').read_text())
    modules = set()
    for row in entries:
        name = row['module']
        modules.add(name)
        old = module_file(native, name).read_bytes()
        patched = module_file(catalog, name).read_bytes()
        target = module_file(output, name)
        assert digest(old) == row['source_sha256']
        assert digest(target.read_bytes()) == row['result_sha256']
        reasons = []
        if name in keep_bridge:
            reasons.append('catalog-adapter import')
        if old != patched:
            reasons.append('catalog-specific source')
        if reasons:
            target.write_bytes(patched)
        row['kept_complete'] = reasons
        row['applied_removed_ranges'] = 0 if reasons else row['removed_ranges']
        data = target.read_bytes()
        row['catalog_bytes'] = len(patched)
        row['final_bytes'] = len(data)
        row['final_sha256'] = digest(data)
    if not keep_bridge <= modules:
        raise ValueError(f'Missing catalog adapter modules: {sorted(keep_bridge - modules)}')
    summary = {
        'jd_jones_source': '4929a3c843e8b8c2905581575d9d5644694e0c79',
        'kernel_ranges_sha256': digest(ranges.read_bytes()),
        'bridge_modules': sorted(keep_bridge),
        'ordinary_catalog_source_bytes': sum(r['catalog_bytes'] for r in entries),
        'pruned_catalog_source_bytes': sum(r['final_bytes'] for r in entries),
        'removed_named_command_ranges': sum(r['applied_removed_ranges'] for r in entries),
        'modules': entries,
    }
    (output/'catalog-pruning.json').write_text(json.dumps(summary, indent=2) + '\n')
    print({k: v for k,v in summary.items() if k not in ('bridge_modules', 'modules')})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ['native','catalog','packet','ranges','output']:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    assemble(args.native, args.catalog, args.packet, args.ranges, args.output)
