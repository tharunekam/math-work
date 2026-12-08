"""Run the three new fixed-conductor proof modules on the pinned upstream definitions."""
import argparse
from pathlib import Path
import importlib.util
import json
import sys

here = Path(__file__).resolve().parent
base = here.parent.parent / 'shape-dimension'
spec = importlib.util.spec_from_file_location('shape_grade', base / 'grade.py')
grade = importlib.util.module_from_spec(spec)
spec.loader.exec_module(grade)
manifest = json.loads((here / 'provider-manifest.json').read_text())
grade.PINNED.update(manifest['sources'])
grade.MODULES = manifest['declarations']
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('module', nargs='?', choices=[name for name, _ in grade.MODULES])
selected = parser.parse_args().module
if selected is not None:
    grade.MODULES = [item for item in grade.MODULES if item[0] == selected]
print('Stock modules: ' + ', '.join(name for name, _ in grade.MODULES), flush=True)
sys.exit(grade.run())
