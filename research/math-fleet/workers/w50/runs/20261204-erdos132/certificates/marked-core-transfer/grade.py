"""Compile the physical marked-core transfer against the exact canonical definitions."""
from pathlib import Path
import importlib.util
import shutil
import sys
from hashlib import sha256

here = Path(__file__).resolve().parent
base = here.parent / 'shape-dimension'
spec = importlib.util.spec_from_file_location('shape_grade', base / 'grade.py')
grade = importlib.util.module_from_spec(spec)
spec.loader.exec_module(grade)
even = here.parent.parent / 'finite' / 'SaturatedEven.lean'
if sha256(even.read_bytes()).hexdigest() != '19df4839383b1c6595dde8e2f52fcdf660248655ebdaaa977b94c81d8b09b359':
    raise ValueError('SaturatedEven source changed')
shutil.copyfile(even, base / even.name)
for name in ('MarkedCoreTransfer.lean','OddOrbitCapacity.lean'):
    shutil.copyfile(here / name, base / name)
grade.MODULES = grade.MODULES[:3] + [
    ('SaturatedEven',['saturated_counts','even_saturated_counts']),
    ('MarkedCoreTransfer',['erase_singleton','protected_deletion','interval']),
    ('OddOrbitCapacity',['edge_upper','edge_present','rare_of_reduced_capacities']),
]
sys.exit(grade.run())
