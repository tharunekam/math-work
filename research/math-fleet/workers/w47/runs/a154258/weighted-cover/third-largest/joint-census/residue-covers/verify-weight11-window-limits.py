"""Replay positive assignments in the finite wildcard relaxation on the smaller full grid."""
import json
import sys
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def load(name,path):
    spec=spec_from_file_location(name,HERE/path)
    result=module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

def main():
    receipt=json.loads((HERE/"weight11-window-limits.json").read_text())
    basis=json.loads((HERE/receipt["basis"]).read_text())
    base=load("limit_conductor","conductor-wildcards.py")
    quota=load("limit_quotas","verify-period-quotas.py")
    window=load("limit_grid","verify-conductor-window.py")
    classification=load("limit_blocks","verify-conductor-partitions.py")
    qr,census,groups,grids=classification.setup(basis,HERE/basis["base_quota"],base,quota,window)
    for row in receipt["cases"]:
        p,m=row["parity"],row["M"]
        moduli=list(census[str(m)]["ps"])
        wild=0
        for i in qr["cases"][str(m)]["groups"]:
            moduli.extend(qr["groups"][i]["factors"])
            g=groups[p,i]
            wild+=g["wild"]
            for b in g["blocks"]:
                moduli.extend([int(b["display"])]*b["copies"])
        choices=list(map(int,row["choices"]))
        assert len(choices)==len(moduli) and all(0<=a<q for a,q in zip(choices,moduli))
        missed=sum(all(x%q!=a for a,q in zip(choices,moduli)) for x,_ in grids[p])
        assert missed==row["left"]<=wild==row["wild"]
        print("finite relaxation feasible",p,m,missed,wild)

if __name__=="__main__":
    main()
