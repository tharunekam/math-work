"""Stock Lean checker for odd cyclotomic trace and physical polygon bounds."""
from pathlib import Path
import importlib.util
import shutil
import sys

here = Path(__file__).resolve().parent
base = here.parent / 'shape-dimension'
spec = importlib.util.spec_from_file_location('shape_grade', base / 'grade.py')
grade = importlib.util.module_from_spec(spec)
spec.loader.exec_module(grade)
grade.MODULES = [
  [
    "PunctureFibers",
    [
      "loss",
      "surviving",
      "rotation_survival"
    ]
  ],
  [
    "TorsionEnergy",
    [
      "expand",
      "representatives"
    ]
  ],
  [
    "TorsionDensityBudget",
    [
      "bank_count",
      "restrict_classes",
      "tested_threshold",
      "half_survival"
    ]
  ],
  [
    "TorsionAllOrders",
    [
      "all_order_survival",
      "hundred_one",
      "thousand_nine"
    ]
  ]
]
for name, _ in grade.MODULES:
    folder = here.parent / 'punctured-odd-polygons' if name == 'PunctureFibers' else here
    shutil.copyfile(folder / (name + '.lean'), base / (name + '.lean'))
sys.exit(grade.run())
