"""Bind the complete single-file Lean source and the original positive-density obligation."""

import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
DENSITY_PACKET = HERE.parent
BASE_PACKET = DENSITY_PACKET.parent
SOURCE = 'A382837DensityProof'
BUNDLE_SHA = '4a6be11dd2935500f142ded733ef430ce9b564dd7ba0e95836f4396d37801bf3'
MODULAR_MANIFEST_SHA = 'be6d4dd8cf23a61b30d8d577f4a47085d7730abb068dc07dbf68a755eede1fd3'
MODULAR_RECEIPT_SCRIPT_SHA = '8e67a7023f480b156f420a7fd5c1e8959f22b2084e0f97a207bb9dfd86a00ea0'
MODULAR_COMMIT = '4b90452ca3da6f12dc4b660da07393cc4907947c'
GENERATION_SHA = '05eda3d0c9b932de1a3623d5ac494ac6b5c5a470f10593e7d967631586f319b0'
MODULAR_RUN = '47277324819'
GUARDS = ['example : A071324.MedianConjecture := A071324.median',
          'example : A382837Density.DensityExists := A382837Density.density_exists',
          'example : ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d) := A382837Density.positive_density_exists']


def checked(path, sha):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != sha:
        raise ValueError(f'Digest mismatch at {path.name}')
    return data


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def stage(formal, results):
    results.mkdir(parents=True, exist_ok=True)
    original_path = DENSITY_PACKET / 'checker/manifest.json'
    manifest = json.loads(checked(original_path, MODULAR_MANIFEST_SHA))
    generation = json.loads(checked(HERE/'generation.json', GENERATION_SHA))
    source = checked(HERE/(SOURCE+'.lean'), BUNDLE_SHA)
    if generation['source_run'] != MODULAR_RUN or generation['source_commit'] != MODULAR_COMMIT:
        raise ValueError('Incorrect verified modular source run')
    entries = {m['name']: m for m in manifest['modules']}
    statements = ('A071324Statement', 'TotientDensityTarget')
    order = [*statements, *(n for n in entries if n not in statements)]
    if len(order) != 36 or [x['name'] for x in generation['source_components']] != order:
        raise ValueError('Incomplete source mapping')
    expected = bytearray()
    for name, record in zip(order, generation['source_components'], strict=True):
        entry = entries[name]
        folder = BASE_PACKET/'lean' if entry['role'] == 'checked_median_dependency' else DENSITY_PACKET/'lean'
        body = checked(folder/(name+'.lean'), entry['sha256'])
        if name in statements:
            (results/(name+'.lean')).write_bytes(body)
        if name != statements[0]:
            expected.extend(f'\n/- Source module: {name}.lean -/\nsection\n'.encode())
            lines = body.splitlines(keepends=True)
            removed = []
            while lines and lines[0].startswith(b'import '):
                removed.append(lines.pop(0).decode('ascii').split()[1])
            if removed != record['removed_imports']:
                raise ValueError(f'Incorrect stripped imports at {name}')
            body = b''.join(lines)
        if (record['source_sha256'] != entry['sha256'] or record['output_byte_offset'] != len(expected)
                or record['preserved_bytes'] != len(body) or record['preserved_sha256'] != hashlib.sha256(body).hexdigest()):
            raise ValueError(f'Incorrect retained source range at {name}')
        expected.extend(body)
        if name != statements[0]:
            expected.extend(b'\nend\n')
    if bytes(expected) != source or len(source) != 168375 or re.findall(br'^import (.+)$',source,re.M) != [b'Mathlib']:
        raise ValueError('Standalone source differs from frozen modular proofs')
    (formal/(SOURCE+'.lean')).write_bytes(source)
    (results/(SOURCE+'.lean')).write_bytes(source)
    shutil.copyfile(original_path, results/'verified-modular-manifest.json')
    shutil.copyfile(HERE/'generation.json', results/'generation.json')
    manifest['modules'] = [{'name':SOURCE,'sha256':BUNDLE_SHA,'role':'standalone_complete_density_proof'}]
    lines = ['import '+SOURCE, '']
    locations = {}
    for name in manifest['declarations']:
        lines.extend(['#check '+name, '#print axioms '+name])
        locations[name] = len(lines)
    if len(locations) != 147 or not {'A382837Density.density_exists','A382837Density.positive_density_exists'} <= set(locations):
        raise ValueError('Expected full original audit coverage')
    lines.extend(['', *GUARDS])
    audit = ('\n'.join(lines)+'\n').encode()
    for directory in (formal, results):
        (directory/'DivisorDensityAudit.lean').write_bytes(audit)
    write_json(results/'manifest.json', manifest)
    write_json(results/'audit-lines.json', locations)


def receipt(results):
    checker = DENSITY_PACKET/'checker/receipt.py'
    checked(checker, MODULAR_RECEIPT_SCRIPT_SHA)
    rc = subprocess.run([sys.executable,'-I',str(checker),str(results)],check=False).returncode
    receipt_path = results/'research-receipt.json'
    record = json.loads(receipt_path.read_bytes())
    record.update(kind='unregistered_standalone_positive_density_kernel_check',
                  standalone_sha256=BUNDLE_SHA, standalone_bytes=168375,
                  verified_source_module_count=36, verified_modular_run=MODULAR_RUN,
                  original_median_statement_was_preserved=True,
                  original_density_statement_body_was_preserved=True)
    write_json(receipt_path, record)
    return rc


if __name__ == '__main__':
    if sys.argv[1] == 'stage':
        stage(Path(sys.argv[2]),Path(sys.argv[3]))
    elif sys.argv[1] == 'receipt':
        sys.exit(receipt(Path(sys.argv[2])))
    else:
        raise ValueError('Unknown checker command')
