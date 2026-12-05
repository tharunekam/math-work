"""Recover all 924 states and their exact source paths without using solver output."""
import hashlib
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE/"upstream"))
from state_replay import extract_leaves, verify_encoding, words

source = (HERE/"upstream/original-board.lean").read_text()
assert hashlib.sha256(source.encode()).hexdigest() == "8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15"
verify_encoding(source)
leaves = extract_leaves(source, 118)
assert len(leaves) == 924
edges = {int(i):(op, int(parent), int(q)) for i,op,parent,q in
         re.findall(r"^private def t118_(\d+) : State := (choose|erase) t118_(\d+) (\d+)$",source,re.M)}
destination = Path(sys.argv[1])
destination.mkdir(parents=True, exist_ok=True)
with (destination/"states.txt").open("w") as out:
    for k,(r,e) in leaves:
        print(k, *words(r), *words(e), file=out)
pins = {}
for k,_ in leaves:
    route = []
    child = k
    while child:
        op, child, p = edges[child]
        route.append([p, op == "choose"])
    pins[k] = list(reversed(route))
(destination/"paths.json").write_text(json.dumps(pins, separators=(",",":"))+"\n")
with (destination/"raw-pins.txt").open("w") as out:
    for k in sorted(pins):
        fixed = [(118,True),(217,True)] + [(q,False) for q in range(108,118)] + pins[k]
        red = {q for q,v in fixed if v}
        blue = {q for q,v in fixed if not v}
        assert not red & blue
        print(k, *words(red), *words(blue), file=out)
