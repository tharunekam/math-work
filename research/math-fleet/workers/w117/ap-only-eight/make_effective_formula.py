"""Materialize the exact 21,646-clause DIMACS formula corresponding to appendSelected effective44."""
import hashlib
import json
from pathlib import Path
import sys

original, rows, output = map(Path,sys.argv[1:])
raw = original.read_bytes()
selected = rows.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
assert hashlib.sha256(selected).hexdigest()=="771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e"
first,body=raw.split(b"\n",1)
head,append=selected.split(b"\n",1)
assert first.split()==[b"p",b"cnf",b"278",b"21602"] and head==b"p cnf 278 44"
assert len(body.splitlines())==21602 and len(append.splitlines())==44
assert body.endswith(b"\n") and append.endswith(b"\n")
out=b"p cnf 278 21646\n"+body+append
output.write_bytes(out)
print(json.dumps({"original_sha256":hashlib.sha256(raw).hexdigest(),
    "appended_rows_sha256":hashlib.sha256(selected).hexdigest(),
    "augmented_sha256":hashlib.sha256(out).hexdigest(),"bytes":len(out),
    "variables":278,"original_clauses":21602,"additional_clauses":44,
    "additional_DIMACS_ids":[21603,21646]},indent=2))
