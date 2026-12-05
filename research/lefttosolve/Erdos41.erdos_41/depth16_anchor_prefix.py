"""Generate the immutable prefix-sharded equality-face search from its exact baseline."""
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
original = (here / "depth16_anchor.cpp").read_bytes()
assert hashlib.sha256(original).hexdigest() == "0309caa44d962775130f471270ba4732f6c569a7af95f667c85d79db038060f0"
source = original.decode()
edits = json.loads(r'''[
  [
    "    bool stop_on_solution;",
    "    bool stop_on_solution;\n    std::array<int, max_rank> fixed_after_second{};"
  ],
  [
    "        if (rank == 2 && second >= 0) {\n            lo = std::max(lo, second);\n            hi = std::min(hi, second);\n        }",
    "        const int forced = rank == 2 ? second : fixed_after_second[rank - 1];\n        if (forced > 0) {\n            lo = std::max(lo, forced);\n            hi = std::min(hi, forced);\n        }"
  ],
  [
    "    if (argc != 8) return 2;",
    "    if (argc < 8 || argc > 11) return 2;"
  ],
  [
    "    s.run();",
    "    for (int arg = 8; arg < argc; ++arg) {\n        int rank = arg - 5;\n        int value = std::stoi(argv[arg]);\n        if (rank >= s.anchor_rank || value < 1) return 2;\n        s.fixed_after_second[rank - 1] = value;\n    }\n    s.run();"
  ]
]''')
for old, new in edits:
    assert source.count(old) == 1
    source = source.replace(old, new)
result = source.encode()
assert hashlib.sha256(result).hexdigest() == "4c1fb1a66b882dd463db97d31b9ef6f62febbb9959d105bfd268b4ea0de8d967"
(here / "depth16_anchor_prefix.cpp").write_bytes(result)
