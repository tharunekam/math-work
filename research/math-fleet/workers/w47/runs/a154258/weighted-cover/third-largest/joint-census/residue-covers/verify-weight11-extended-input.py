"""Reconstruct the exact cofactor domains for the larger weight-eleven grid."""
import json
import sys
from importlib.util import spec_from_file_location,module_from_spec
from math import prod
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def load(name,filename):
    spec=spec_from_file_location(name,HERE/filename)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    data=json.loads((HERE/"weight11-extended-input.json").read_text())
    receipt=json.loads((HERE/"weight11-residue-partitions.json").read_text())
    base=load("ext_conductor","conductor-wildcards.py")
    window=load("ext_window","verify-conductor-window.py")
    quota=load("ext_quota","verify-period-quotas.py")
    part=load("ext_part","verify-conductor-partitions.py")
    qr,census,groups,_=part.setup(receipt,HERE/receipt["base_quota"],base,quota,window)
    residual={}
    for (p,i),row in groups.items():
        expected=prod(int(b["part"]) for b in row["blocks"])*int(row["free"])
        assert residual.setdefault(i,expected)==expected
    for i,g in enumerate(qr["groups"]):
        known=set()
        if "remaining_prime" in g:
            known.add(int(g["remaining_prime"]))
        for p in (0,1):
            for block in groups[p,i]["blocks"]:
                if block["proof"] in ("prime-by-lower-bound","pocklington"):
                    known.add(int(block["display"]))
        for q in known:
            assert residual[i]%q==0
            while residual[i]%q==0:
                residual[i]//=q
    for par in data:
        ids=sorted({i for m in par["conductors"] for i in qr["cases"][str(m)]["groups"]})
        assert ids==par["group_ids"]
        x=prod(residual[i] for i in ids)
        assert x==int(par["X"])
        print(par["p"],len(ids),x.bit_length())

if __name__=="__main__":
    main()
