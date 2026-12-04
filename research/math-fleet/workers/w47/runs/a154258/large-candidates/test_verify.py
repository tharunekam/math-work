"""Corrupt one checked object at a time and require verification to reject it."""
from copy import deepcopy
import json
from pathlib import Path
from verify import check

base=Path(__file__).resolve().parent
data=json.loads((base/"witnesses.json").read_text())
classes=json.loads((base/"../crt-search/classes.json").read_text())
print("original", check(data,classes))
large=next(p for p,cert in data["certificates"].items() if cert!="trial")
for kind in ("insufficient_product","invalid_base","wrong_index","missing_input","unreferenced_leaf"):
    changed=deepcopy(data)
    if kind=="insufficient_product":
        changed["certificates"][large]=[]
    elif kind=="invalid_base":
        changed["certificates"][large][0][2]=1
    elif kind=="wrong_index":
        changed["witnesses"][0]["s"]+=1
    elif kind=="missing_input":
        changed["witnesses"].pop()
    else:
        changed["certificates"]["1000000008"]="trial"
    try:
        check(changed,classes)
    except AssertionError:
        print(kind, "rejected")
    else:
        raise AssertionError(f"{kind} erroneously accepted")
