"""Add the sharp-rank sources to the same stock checker as the frame-free physical theorem."""
from pathlib import Path
import importlib.util
import shutil
import sys

here = Path(__file__).resolve().parent
base = here.parent / 'shape-dimension'
spec = importlib.util.spec_from_file_location('shape_grade', base / 'grade.py')
grade = importlib.util.module_from_spec(spec)
spec.loader.exec_module(grade)
modules = [
  [
    "ShapeBisectors",
    [
      "shared_endpoint",
      "fresh_bisector",
      "line_meet",
      "single_line",
      "preserve"
    ]
  ],
  [
    "SharpSpokeCounts",
    [
      "pair_unique",
      "almost_all_new"
    ]
  ],
  [
    "SharpBudget",
    [
      "mono",
      "one",
      "two",
      "exact_bound"
    ]
  ],
  [
    "SharpConstruction",
    [
      "sparse_own_coordinates"
    ]
  ],
  [
    "SharpShape",
    [
      "normalized",
      "arbitrary_shape",
      "intrinsic",
      "rare_count",
      "two_rare"
    ]
  ]
]
for name, required in modules:
    filename = name + '.lean'
    shutil.copyfile(here / filename, base / filename)
    grade.MODULES.append((name, required))
sys.exit(grade.run())
