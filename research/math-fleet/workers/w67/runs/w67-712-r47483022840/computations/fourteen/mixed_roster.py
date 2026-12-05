from itertools import combinations
import sys
from pathlib import Path
import json
rows=json.loads(Path(sys.argv[1]).read_text())
if len(rows)!=138 or {row["canonical_index"] for row in rows}!=set(range(138)): raise ValueError("invalid mixed-label roster")
Path(sys.argv[2]).write_text("".join(format(int(row["mask"]),"0286b")[::-1]+"\n" for row in rows))
