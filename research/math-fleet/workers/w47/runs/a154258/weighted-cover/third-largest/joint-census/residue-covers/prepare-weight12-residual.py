"""Independently multiply the 586 archived exact primitive residuals."""
import hashlib
import json
from math import prod
from pathlib import Path
import sys

sys.set_int_max_str_digits(0)
directory = Path(__file__).resolve().parent / "weight12-unknown-support"
manifest = json.loads((directory/"manifest.json").read_bytes())
groups = []
for part in manifest["parts"]:
    entries = json.loads((directory/part["path"]).read_bytes())
    assert len(entries)==part["items"] and entries[0]["period"]==part["first_period"] and entries[-1]["period"]==part["last_period"]
    groups.extend(entries)
assert len(groups)==586 and len({row["period"] for row in groups})==586
modulus = prod(int(row["residual"]) for row in groups)
assert modulus.bit_length()==3666267
encoded = str(modulus).encode("ascii")
assert hashlib.sha256(encoded).hexdigest()=="03e5267fbb0f8863771460973c491fcedc58d8d2663aad93f28eb7ae4db49f99"
Path(sys.argv[1]).write_bytes(encoded)
