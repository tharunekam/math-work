"""Run the complete planar connected-specialization declarations and parity expansion on the pinned upstream definitions."""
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
sys.exit(grade.run())
