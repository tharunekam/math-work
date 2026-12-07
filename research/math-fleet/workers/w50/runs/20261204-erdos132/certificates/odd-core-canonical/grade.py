"""Check the original Euclidean rare-distance operator and the odd regular core."""
from pathlib import Path
import importlib.util
import shutil
import sys
from hashlib import sha256

here = Path(__file__).resolve().parent
base = here.parent / 'shape-dimension'
gate = importlib.util.spec_from_file_location('shape_grade', base / 'grade.py')
grade = importlib.util.module_from_spec(gate)
gate.loader.exec_module(grade)
even = here.parent.parent / 'finite' / 'SaturatedEven.lean'
if sha256(even.read_bytes()).hexdigest() != '19df4839383b1c6595dde8e2f52fcdf660248655ebdaaa977b94c81d8b09b359':
    raise ValueError('SaturatedEven source SHA mismatch')
shutil.copyfile(even, base / even.name)
for name in ['MarkedCoreTransfer', 'OddOrbitCapacity']:
    shutil.copyfile(here.parent / 'marked-core-transfer' / (name + '.lean'), base / (name + '.lean'))
for name in ["TraceDoubling","TraceInterpolation","AmbientTrace","PhysicalOddSpokes","OddGridAxis","OddGridSpectrum","OddSignedOrbit","OddOrbitPure","OddOrbitRows"]:
    shutil.copyfile(here.parent / 'odd-trace-doubling' / (name + '.lean'), base / (name + '.lean'))
for name in ["OddExtendedRange","OddPrimaryGeometry","OddRealRarity","OddPlaneTransport","OddProtectedCore","OddSimilarity"]:
    shutil.copyfile(here / (name + '.lean'), base / (name + '.lean'))
grade.PINNED.update({
  "CyclotomicPowerWitness": {
    "repository": "tharunekam/math-work",
    "ref": "ab3bdffc6b1d69a462304c460a899d9c01259425",
    "path": "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/cyclotomic-power-witness/CyclotomicPowerWitness.lean",
    "sha256": "333522a792af77f83c23aec06f41d2281700f99b36e46a37b31a6071f2cf8eac"
  },
  "CrossOnlyRarity": {
    "repository": "tharunekam/math-work",
    "ref": "712c5585baa19107784ece73431dbfe9a8ca3bfd",
    "path": "research/math-fleet/workers/w50/runs/20261204-erdos132/incidence/CrossOnlyRarity.lean",
    "sha256": "d491c8a51b65d3514acbfb10f9631f6470d81a78851061d844585b270de4dcc4"
  }
})
grade.MODULES = grade.MODULES[:3] + [
  [
    "SaturatedEven",
    [
      "saturated_counts",
      "even_saturated_counts"
    ]
  ],
  [
    "MarkedCoreTransfer",
    [
      "erase_singleton",
      "protected_deletion",
      "interval"
    ]
  ],
  [
    "OddOrbitCapacity",
    [
      "rare_of_reduced_capacities"
    ]
  ],
  [
    "OddExtendedRange",
    [
      "interval",
      "odd_interval"
    ]
  ],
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
  ],
  [
    "CyclotomicPowerWitness",
    [
      "power_automorphism",
      "physical_power",
      "physical_double",
      "root_lift"
    ]
  ],
  [
    "CrossOnlyRarity",
    [
      "ordered_relation",
      "distance"
    ]
  ],
  [
    "OddPrimaryGeometry",
    [
      "root_mem",
      "double_spokes",
      "geometry"
    ]
  ],
  [
    "OddRealRarity",
    [
      "rowcount",
      "core_rare",
      "orbit_rare",
      "capped"
    ]
  ],
  [
    "OddPlaneTransport",
    [
      "model_inverse",
      "spectrum_image",
      "arc_bound",
      "rare_bound",
      "capped"
    ]
  ],
  [
    "OddProtectedCore",
    [
      "repeat_arc",
      "canonical"
    ]
  ],
  [
    "OddSimilarity",
    [
      "pullback",
      "canonical"
    ]
  ]
]
for name, reports in [
  [
    "BareSpectrum",
    [
      "old_size",
      "old_contained",
      "outsider_room"
    ]
  ],
  [
    "BareOddGeometry",
    [
      "overlaps_old",
      "unique_radius",
      "single_orbit_for",
      "geometry"
    ]
  ],
  [
    "BareOddRare",
    [
      "core_rare",
      "orbit_rare",
      "capped"
    ]
  ],
  [
    "BareOddCanonical",
    [
      "repeat_arc",
      "capped",
      "canonical",
      "similarity"
    ]
  ]
]:
    shutil.copyfile(here.parent / 'odd-polygon-extensions' / (name + '.lean'), base / (name + '.lean'))
    grade.MODULES.append((name, reports))
sys.exit(grade.run())
