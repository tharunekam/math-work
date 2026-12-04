#!/usr/bin/env python3
"""Make the source-faithful single-import submission from exact module bytes."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAMES = ['SavageStatement', 'SavageData', 'SavageReflection', 'SavagePrefix',
         'SavageConcrete', 'SavageAssembly', 'SavageGo', 'SavageEssential']

def assemble(source):
    parts = ['import Mathlib\n\n',
        '/-! Savage Go: a reachable six-turn capture cycle.\n'
        'Source definitions and proposition credited to @grp06, pending OMA PR182447.\n'
        'Proof and stronger per-stone certificate: research claim math-work#159. -/\n']
    for name in NAMES:
        body = ''.join(line for line in (source/(name+'.lean')).read_text().splitlines(keepends=True)
                       if not line.startswith('import '))
        parts += ['\nsection -- '+name+'\n', body, '\nend\n']
    parts += ['\ntheorem main : OMA.S_mo_455291.SourceTarget := OMA.S_mo_455291.main\n']
    return ''.join(parts).encode()

if __name__ == '__main__':
    data = assemble(ROOT/'lean')
    assert len(data) < 524288
    out = ROOT/'lean'/'SavageStandalone.lean'
    out.write_bytes(data)
    print(json.dumps({'path':str(out),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}))
