#!/usr/bin/env python3
"""Partition one fixed Lean source, preserving every declaration and proof body.

Usage: python3 split_nineteen_cover.py --evidence /path/to/math-work --out /path/to/staging
Then run hosted_modules.py on full-manifest.json, or pilot-manifest.json first.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

BASE = 'abccf89b8df6ccf2803602eccffc18c7a978f6e9'
EXP = 'research/math-fleet/workers/w868/experiments/'
INPUT_HASH = '126d65da2701a3d6ac0bbb44037b4c309838f78f15cd17cdfb8e04c3b3dd37f8'
NAMESPACE = 'W868.NineteenCover'
DATA = {
    'FoldRefutation': '973ed36321288dfa8d983c9bb2d8dcad6f8d0c4ea47544dfa41851e0c268f2b1',
    'NonfoldData': '7fb846cc1f4040f9564c7b1f5460941f1683f9cd1aa4667189cbcd34aae55182',
    'NineteenFaceWitness': '065ce394e5d2dd640cf6c432ae81a82f40e2bf263826f25b8f03926a19d1b291',
    'NineteenCoverData': '40f890190211d03a71734646b2f1c8952525d7a3a85bd3232e805119e63e1d2c',
}
FLAGS = {'schema_version': 1, 'toolchain': 'leanprover/lean4:v4.33.1',
         'compiler_commit': '819816b2e0a3bf405af45ae5c7af2491d8f5bee6',
         'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'], 'generated_root': '.'}
sha = lambda b: hashlib.sha256(b).hexdigest()

def emit_json(path, x):
    path.write_text(json.dumps(x, indent=2) + '\n', encoding='utf-8')

def metadata(name, pathkey, path, data):
    return {'module': 'W868Draft.' + name, pathkey: path, 'source_commit': BASE, 'sha256': sha(data),
            'expected_declarations': re.findall(r'^#print axioms ([\w.]+)\s*$', data.decode(), re.M)}

def build(evidence, out):
    target = out / 'W868Draft'
    target.mkdir(parents=True, exist_ok=True)
    rows = {}
    for name, checksum in DATA.items():
        path = EXP + name + '.lean'
        data = (evidence / path).read_bytes()
        if sha(data) != checksum:
            raise ValueError('Noncanonical dependency: ' + path)
        rows[name] = metadata(name, 'repository_path', path, data)
    src = (evidence / (EXP + 'NineteenCover.lean')).read_bytes()
    if sha(src) != INPUT_HASH:
        raise ValueError('Wrong canonical NineteenCover source')
    s = src.decode()
    a = s.index('/-- Each proof below')
    b = s.index('theorem rows0 :', a)
    c = s.index('theorem all_rows (', b)
    definitions = s[:a]
    declarations = s[b:c]
    assembly = s[c:]
    options = s[s.index('set_option autoImplicit false'):s.index('def every :')]
    assert options.endswith('open W868.SmallestNonfold.Data (face)\n\n')
    expected_names = ['rows' + str(i) for i in range(23)] + ['column' + str(i) for i in range(22)]
    matches = re.findall(r'^(theorem (rows\d+|column\d+) :[^\n]+ := by decide)\n', declarations, re.M)
    if [k for _, k in matches] != expected_names or [x for x in declarations.splitlines() if x] != [line for line, _ in matches]:
        raise ValueError('Missing, duplicated or unexpected numerical declarations')
    generic = 'NineteenCoverDefs'
    def mksource(name, text):
        p = target / (name + '.lean')
        data = text.encode()
        p.write_bytes(data)
        rows[name] = metadata(name, 'source_path', 'W868Draft/' + p.name, data)
    mksource(generic, definitions + 'end ' + NAMESPACE + '\n\n#print axioms ' + NAMESPACE + '.every_sound\n')
    units = []
    for line, k in matches:
        suffix = ('Row' + k[4:]) if k.startswith('rows') else ('Column' + k[6:])
        unit = 'NineteenCover' + suffix
        units.append(unit)
        mksource(unit, 'import W868Draft.' + generic + '\n\n' + options + line + '\n\nend ' + NAMESPACE +
                 '\n\n#print axioms ' + NAMESPACE + '.' + k + '\n')
    # Normal import path and fully qualified final theorem names are unchanged.
    mksource('NineteenCover', ''.join('import W868Draft.' + u + '\n' for u in units) + '\n' + options + assembly)
    allmods = [*DATA, generic, *units, 'NineteenCover']
    pilot = [*DATA, generic, 'NineteenCoverRow0', 'NineteenCoverColumn0', 'NineteenCoverColumn21']
    for label, names in [('pilot', pilot), ('full', allmods)]:
        emit_json(out / (label + '-manifest.json'), {**FLAGS, 'modules': [rows[name] for name in names]})
    emit_json(out / 'provenance.json', {'parent': BASE, 'original_sha256': INPUT_HASH,
        'unmodified_parts_sha256': {'definitions': sha(definitions.encode()), 'declarations': sha(declarations.encode()),
                                    'final_theorems_and_prints': sha(assembly.encode())},
        'units': [rows[u] for u in units], 'assembly_module': rows['NineteenCover'],
        'scope': '45 original decide proof bodies and three final assembly bodies; imports, visibility scope and audit commands split by file; no change of proposition or source data.'})

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--evidence', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    build(args.evidence, args.out)
