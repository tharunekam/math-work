"""Compute width-dependent constants in the four-change counting bound."""
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json

spec = spec_from_file_location("jacobi_screen", Path(__file__).with_name("replay.py"))
screen = module_from_spec(spec)
spec.loader.exec_module(screen)
weights = Counter()
for *_, mass, pairs in screen.density()["states"]:
    coefficient = sum(10 - max(*up, *down) for up in pairs for down in pairs
                      if sum(up) == sum(down))
    weights[(len(pairs), coefficient)] += Fraction(mass)
print(json.dumps([dict(unequal_pairs=k, cyclic_count_coefficient=c, density=str(m))
                  for (k,c),m in sorted(weights.items())], indent=2))
