"""Verify every declared native alternative by its original table and original point flags.

Uses only standard Python. In CHECKOUT the coverage files and prior canonical
bank are taken from W102. For a saved local copy, --local accepts the same named
inputs and scope files as the cold verification staging directory.
"""
import argparse
import base64
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import runpy
import zlib

WORLDS=(134,80,93,97,141,72,118,191,91,126,127,165,183,190,73,76,96,105,119,184,104,106,157,74)
def load(p):return json.loads(p.read_bytes())

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--local",action="store_true")
    args=parser.parse_args()
    root=args.directory.resolve()
    if args.local:
        helper=root/"verify-rare-third-domains.py"
        bank_file=root/"native-bank.json"
        flags_dir=root
        bare_file=root/"fixed-host-quotient.json"
        signed_file=root/"early-mask.json"
        dataset={w:load(root/"native-world-audit"/f"world-{w}.json")["cases"] for w in WORLDS}
    else:
        base=root/"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323"
        flags_dir=base/"short-domain"
        direction=flags_dir/"direction-33-native"
        expansion=direction/"aperiodic-optional/class-expansion"
        p=expansion/"primary1660-support24/fourth/pair19-24"
        helper=p/"verify-rare-third-domains.py"
        bank_file=base/"template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"
        bare_file=direction/"fixed-host-quotient.json"
        signed_file=expansion/"unique-primary-1660-forbidden-cells-full.json"
        folder=p/"next-required"
        dataset={}
        for w in WORLDS:
            first=load(folder/f"world-{w}.json")["cases"]
            second=folder/f"world-{w}-next-support.json"
            dataset[w]=first+(load(second)["cases"] if second.exists() else [])
    api=runpy.run_path(str(helper))
    geometry=api["G"]
    tables={}
    by_mark=[]
    bank=load(bank_file)
    signed=zlib.decompress(base64.b64decode(load(signed_file)["zlib_base64"],validate=True))
    assert sha256(signed).hexdigest()=="c1e233cdc07e82f256bae02d5ad957a063631b0693a0a33d0cebfc3fa016decb"
    for mark in range(36):
        rows=dict(api["scan"](bank,mark))
        by_mark.append(rows)
        tables.update({f"{mark}:{i}":H for i,H in rows.items()})
    assert len(tables)==59984
    bare=geometry["bare_table"](load(bare_file)["catalogue"])
    flags=b"".join(zlib.decompress(base64.b64decode(load(flags_dir/f"bare-physical-flags-{i}.json")["flags_zlib_base64"],validate=True)) for i in (0,1150,2300,3450))
    assert sha256(flags).hexdigest()=="ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0"
    summary=Counter()
    open_ids={}
    for world,cases in dataset.items():
        for case in cases:
            mark=case["mandated"]
            keys=case["keys"]
            assert case["world"]==world and mark!=case["original_pending_hosted_support"]
            assert all(int(key.split(":")[0])!=mark for key in keys)
            fixed=[tables[key] for key in keys]
            possible={i:H for i,H in by_mark[mark].items() if api["valid"](H,fixed,signed)}
            assert sorted(possible)==sorted(case["required_initial_ids"])
            named={r["id"]:dict(r["cells"]) for r in case["candidate_tables"]}
            assert len(named)==len(case["candidate_tables"]) and named==possible
            expected={(tuple(keys+[f"{mark}:{i}"])):H for i,H in possible.items()}
            actual={tuple(q["keys"]):q["record"] for q in case["direct"]}
            assert len(actual)==len(case["direct"]) and set(expected)==set(actual)
            still=[]
            for k,H in expected.items():
                outcome,joins=geometry["replay"]({"reason":None,"proof":actual[k]},
                                                 [t.items() for t in [*fixed,H]],bare,flags)
                summary[outcome]+=1
                summary["signed_joins"]+=joins
                if outcome=="unclassified":still.append(k[-1])
            open_ids["/".join(keys)]=sorted(still)
            summary["complete_required_marks"]+=1
            summary["candidate_rows"]+=len(expected)
    assert summary=={"complete_required_marks":77,"candidate_rows":9627,"capacity":1989,
                     "exterior":7544,"unclassified":94,"signed_joins":84986}
    print(json.dumps({"worlds":len(WORLDS),"complete_native_bank":len(tables),
                      "verified":dict(summary),"unclassified_after_direct":open_ids},sort_keys=True))
if __name__=="__main__":main()
