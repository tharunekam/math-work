#!/usr/bin/env python3
"""Prepare the owned row716 diagnostic by changing only frozen row bindings."""
from pathlib import Path
import ast
import hashlib
import json
import shutil

ROOT = Path('/workspace/scratch/8689b715cd6a')
BUILD = ROOT / 'row716-9a73-build'
OLD = ROOT / 'row711-9a73-build/packet/verification/erdos1052/session-9a73/row711/generator'
VERIFY = BUILD / 'packet/verification/erdos1052/session-9a73/row716'
GEN = VERIFY / 'generator'
GEN.mkdir(parents=True, exist_ok=True)
(VERIFY / 'inputs').mkdir(exist_ok=True)
identity = json.loads((BUILD / 'inputs/identity.json').read_text())
for old, new in [('OriginalCellOrdinary20149.lean', 'CellOrdinary20149.lean'), ('identity.json', 'identity.json'), ('claim-identity.json', 'claim-identity.json')]:
    shutil.copyfile(BUILD / 'inputs' / old, VERIFY / 'inputs' / new)

trace = (OLD / 'CompactTrace9a73.lean').read_text()
trace = trace.replace('Row711', 'Row716').replace('8573', '20149')
trace = trace.replace('packet_index\\\":711', 'packet_index\\\":716').replace('original_index\\\":198', 'original_index\\\":654')
assert '711' not in trace and '8573' not in trace
old_math = (OLD / 'CompactTrace9a73.lean').read_text().split('/-- Trace a bounded number of segments.')[0].replace('Row711', 'Row716')
assert trace.split('/-- Trace a bounded number of segments.')[0] == old_math
(GEN / 'CompactTrace9a73.lean').write_text(trace)

driver = (OLD / 'run.py').read_text()
driver = driver.replace('CellOrdinary8573', 'CellOrdinary20149')
driver = driver.replace('Row711', 'Row716').replace('row711', 'row716').replace('packet711', 'packet716').replace('packet 711', 'packet 716')
driver = driver.replace('PACKET_INDEX = 711', 'PACKET_INDEX = 716')
driver = driver.replace('"ordinary", 8573, 198,', '"ordinary", 20149, 654,')
driver = driver.replace('b3f0cd3a0c192c8fe7a1d902c0a0834dd5373090', identity['claim_commit'])
driver = driver.replace('363f435e4dfad3479bff9787bb4cbfaf396dcb7f7323f0ee5726f731c24b07bd', identity['source_sha256'])
driver = driver.replace('1f5de26f141885ab97e41dce8b7f2da5b054b57e', identity['source_blob'])
assert '8573' not in driver and 'Row711' not in driver and 'row711' not in driver and 'packet 711' not in driver
ast.parse(driver)
(GEN / 'run.py').write_text(driver)
shutil.copyfile(OLD / 'generate_proofs.py', GEN / 'generate_proofs.py')
shutil.copyfile(BUILD / 'prepare_generator.py', GEN / 'prepare_generator.py')
refs = json.loads((OLD.parent / 'inputs/immutable-references.json').read_text())
(VERIFY / 'inputs/immutable-references.json').write_text(json.dumps(refs, indent=2, sort_keys=True) + '\n')

def bind(path):
    b = path.read_bytes()
    return {'path': str(path), 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

dependencies = [ROOT / 'e1052-build/PureNumericDefault.lean', ROOT / 'math-work/lemmas/H3ResidualF2f3/Composition.lean',
                ROOT / 'math-work/lemmas/H3SegmentedF2f3/Adapter.lean', ROOT / 'math-work/lemmas/E1052Session9a73/Frontier.lean']
before = [bind(p) for p in dependencies] + [bind(p.with_suffix('.olean')) for p in dependencies]
(VERIFY / 'inputs/dependency-bindings-before.json').write_text(json.dumps(before, indent=2, sort_keys=True) + '\n')
provenance = {'status': 'UNTRUSTED_GENERATOR_PREPARATION_ONLY', 'claim_commit': identity['claim_commit'],
              'template_driver': bind(OLD / 'run.py'), 'template_trace': bind(OLD / 'CompactTrace9a73.lean'),
              'emitter_byte_identical': (OLD / 'generate_proofs.py').read_bytes() == (GEN / 'generate_proofs.py').read_bytes(),
              'emitter_template_sha256': bind(OLD / 'generate_proofs.py')['sha256'],
              'emitter_sha256': bind(GEN / 'generate_proofs.py')['sha256'],
              'original_action_and_frontier_code_unchanged': True,
              'run_bounded_ast_identical': ast.dump(next(x for x in ast.parse(driver).body if isinstance(x, ast.FunctionDef) and x.name == 'run_bounded')) == ast.dump(next(x for x in ast.parse((OLD / 'run.py').read_text()).body if isinstance(x, ast.FunctionDef) and x.name == 'run_bounded'))}
assert provenance['run_bounded_ast_identical'] and provenance['emitter_sha256'] == provenance['emitter_template_sha256']
(VERIFY / 'inputs/generator-provenance.json').write_text(json.dumps(provenance, indent=2, sort_keys=True) + '\n')
print(json.dumps({'generator': str(GEN), 'driver_sha256': bind(GEN / 'run.py')['sha256'], 'trace_sha256': bind(GEN / 'CompactTrace9a73.lean')['sha256']}))
