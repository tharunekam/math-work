#!/usr/bin/env python3
"""Flatten checked component sources into the exact single-file OMA submission."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
parts = [
    'spreading/Spreading.lean',
    'cycle/CycleBounds.lean',
    'theory/SpineDetours.lean',
    'theory/ContactArithmetic.lean',
    'spreading/ContactRoutes.lean',
    'spreading/PivotData.lean',
    'cycle/SpreadingRoutes.lean',
    'cycle/SpokeGaps.lean',
    'theory/IncidenceBalance.lean',
    'spreading/LongPivot.lean',
    'cycle/UnitLeg.lean',
    'IntegrationArithmetic.lean',
    'spreading/DegreeSum.lean',
    'Target.lean',
]
header = '''import OMAReductions.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1
import Mathlib

/-!
Nikoghosyan's longest-cycle bound, arXiv:0905.1394v1, Theorem 1 (2009).
This file proves the registered child
Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.
The argument uses an extremal family of disjoint paths off a longest cycle,
counts its terminal degrees, and bounds their attachments to the cycle.
-/
'''
chunks = [header]
manifest = {'target': 'Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1', 'parts': []}
for name in parts:
    src = (root / name).read_bytes()
    txt = src.decode()
    txt = re.sub(r'^import [^\n]*\n', '', txt, flags=re.M)
    chunks += ['\n/- Component: ' + name + ' -/\n', txt.strip() + '\n']
    manifest['parts'].append({'path': name, 'sha256': hashlib.sha256(src).hexdigest(), 'bytes': len(src)})
result = ''.join(chunks).encode()
path = root / 'official-checker/proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean'
path.parent.mkdir(exist_ok=True)
path.write_bytes(result)
manifest['assembled'] = {'path': str(path.relative_to(root)), 'sha256': hashlib.sha256(result).hexdigest(), 'bytes': len(result)}
(root / 'assembly-manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps(manifest['assembled']))
