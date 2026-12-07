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
    "TraceDoubling",
    [
      "affine_identity",
      "at_most_two",
      "equation_nonzero",
      "equation_root",
      "at_most_four",
      "sharp_pair"
    ]
  ],
  [
    "TraceInterpolation",
    [
      "affine_coefficients",
      "quadratic_coefficients",
      "spoke_coefficients"
    ]
  ],
  [
    "AmbientTrace",
    [
      "affine_three",
      "arbitrary_spokes",
      "banks_overlap"
    ]
  ],
  [
    "PhysicalOddSpokes",
    [
      "squared",
      "old_squared",
      "trace_doubled",
      "four"
    ]
  ],
  [
    "OddGridAxis",
    [
      "trace_fiber",
      "missing_unit",
      "signed_of_collision",
      "axial_for"
    ]
  ],
  [
    "OddGridSpectrum",
    [
      "traces_degree",
      "radial_missing",
      "core_size",
      "outsider_room_for"
    ]
  ],
  [
    "OddSignedOrbit",
    [
      "valid_traces",
      "radial_in_palette",
      "overlaps_core",
      "unique_radius_for",
      "single_orbit_for",
      "single_orbit",
      "population"
    ]
  ],
  [
    "OddOrbitPure",
    [
      "plenty",
      "scale_sqd",
      "second_label",
      "cross_only"
    ]
  ],
  [
    "OddOrbitRows",
    [
      "two_neighbors",
      "besides_grid",
      "outsider_rows",
      "outsider_size"
    ]
  ]
]
for name, _ in grade.MODULES:
    shutil.copyfile(here / (name + '.lean'), base / (name + '.lean'))
sys.exit(grade.run())
