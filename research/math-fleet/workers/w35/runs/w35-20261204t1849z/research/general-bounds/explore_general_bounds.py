"""Bounded search for a stronger lemma usable within w35's exact H1.

This is discovery only, owns no ancestor/root problem, and proves nothing.
The shared discovery engine is imported unchanged; only its initial known
prime set is reduced to the fixed 626 successor chain.
"""
from pathlib import Path
import importlib.util
import json
import sys

root = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('w35_bounds_discovery', root / 'bounds-7841/discover.py')
d = importlib.util.module_from_spec(spec)
spec.loader.exec_module(d)
d.BASE = frozenset((79, 157, 313))
d.ROOTS = frozenset((313,))
d.OUT = root
sys.argv = ['discover', '--max-nodes', '300', '--max-threshold', '10000', '--m-lower', '128',
            '--weighted-lower', '--n-five-budget', '--search-k', '256',
            '--output', 'general-bounds-exploration.json']
d.main()
p = root / 'general-bounds-exploration.json'
v = json.loads(p.read_text())
v.pop('q', None)
v['scope'] = 'Exploratory stronger lemma inside exact w35 H1 only; no other claim'
v['initial_known_primes'] = sorted(d.BASE)
v['initial_roots'] = sorted(d.ROOTS)
p.write_text(json.dumps(v, indent=2) + '\n')
