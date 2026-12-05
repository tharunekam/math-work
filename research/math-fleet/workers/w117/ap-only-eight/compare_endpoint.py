"""Compare the endpoint-only rows to every old candidate and each clause in the actual original CNF."""
import ast
import hashlib
import json
from pathlib import Path
import re
import sys

source, ordinary, catalogue, out = map(Path, sys.argv[1:])
assert hashlib.sha256(catalogue.read_bytes()).hexdigest() == "2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9"
prior = [set(row["clause"]) for row in json.loads(catalogue.read_text())]
old = [set(row["clause"]) for row in json.loads(ordinary.read_text())["placements"]]
assert len(prior) == 1760 and len(old) == 46
def aps(length, sign):
    step = length - 1
    return [set(sign * (a+j*d+1) for j in range(length)) for d in range(1,278//step+1)
            for a in range(278-step*d)]
base = aps(3,-1) + aps(17,1) + [{-(279-2*d), -(279-d)} for d in range(1,140)]
base += [{-278}, {-277}, set(range(262,277))]
record = []
for name, pos in re.findall(r"^def (\w+23) : List Nat := (\[[\d,]+\])$", source.read_text(), re.M):
    cells = ast.literal_eval(pos)
    signed = [-x-1 for x in cells]
    row = set(signed)
    lim = {23 + (255-x if name == "reverse23" else x) for x in [241,228,209,145,170,183,184,149]}
    assert set(cells) == lim and len(cells) == len(row) == 8
    assert all(not (q <= row or row <= q) for q in prior+old)
    assert all(not q <= row for q in base)
    record.append({"name":name, "positions_zero_based":cells, "signed_dimacs":signed})
assert len(record) == 2 and record[0]["signed_dimacs"] != record[1]["signed_dimacs"]
out.write_text(json.dumps({"placements":record, "ambient_interval":[0,278],"external_red":278,
    "compared_prior_catalogue":len(prior), "compared_interior_windows":len(old),"original_CNF_clause_count":len(base),
    "prior_equal_or_subsuming_or_subsumed":0,"interior_equal_or_subsuming_or_subsumed":0,
    "original_CNF_subsuming":0,"source_sha256":hashlib.sha256(source.read_bytes()).hexdigest()},indent=2)+"\n")
