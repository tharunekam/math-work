"""Verify a saved conditional frontier against every eligible original native row.

Run from any directory. CHECKOUT is a W102 checkout at or beyond the listed world
files. Packed bank, preliminary signed mask, physical flags and initial coordinate
catalogue are deliberately checked independently by verify-rare-third-domains.py.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("world",type=int)
    arg.add_argument("--checkout",type=Path,required=True)
    q=arg.parse_args()
    root=q.checkout.resolve()
    base=root/"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323"
    lane=base/"short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24"
    pairs=lane/"fourth/pair19-24"
    here=pairs/"next-required"
    def read(p):return json.loads(p.read_bytes())
    def only(name):
        found=list(base.rglob(name))
        if len(found)!=1:raise ValueError(f"expected one input {name}, found {found}")
        return found[0]
    src=here/f"world-{q.world}.json"
    main_cases=read(src)["cases"]
    assert main_cases and all(c["world"]==q.world for c in main_cases)
    before=read(pairs/f"plane-world-{q.world}.json")
    assert {c["keys"][1] for c in main_cases}==set(before["open"])
    bank=only("native-59984-physical.json")
    signed=only("unique-primary-1660-forbidden-cells-full.json")
    catalogue=only("fixed-host-quotient.json")
    bare=(base/"short-domain")
    fixed=read(pairs/"roster.json")
    def check(path,roster):
        command=[sys.executable,str(pairs/"verify-rare-third-domains.py"),str(path),
                 str(roster),str(catalogue),str(bank),str(signed),str(bare)]
        result=subprocess.run(command,capture_output=True,text=True,check=True)
        return json.loads(result.stdout)
    first=check(src,pairs/"roster.json")
    geometry=here/f"world-{q.world}-physical.json"
    deeper=read(geometry)["results"] if geometry.is_file() else []
    by={tuple(c["keys"]):c for c in main_cases}
    initial={tuple(c["keys"]+[f"{c['mandated']}:{r['id']}"])
             for c,ver in zip(main_cases,first,strict=True) for r in c["candidate_tables"]
             if r["id"] in ver["remaining_ids"]}
    assert all(tuple(r["keys"]) in initial for group in deeper for r in group["checked"])
    # The separate Node physical replay checks every positive terminal in "deeper".
    physical_rejections={tuple(r["keys"]) for group in deeper for r in group["checked"]
        if r["physical"]["status"]=="join_contradiction" or
        r.get("intersection",{}).get("status")=="excluded"}
    open_deep=initial-physical_rejections
    second=here/f"world-{q.world}-next-support.json"
    treated=set()
    late=[]
    if second.is_file():
        later=read(second)["cases"]
        aux=dict(fixed["native_tables"])
        for sec in later:
            prefix=tuple(sec["keys"])
            assert prefix in open_deep and prefix not in treated
            group=by[prefix[:-1]]
            mark=str(group["mandated"])+":"
            k=prefix[-1]
            assert k.startswith(mark)
            aux[k]=next(r["cells"] for r in group["candidate_tables"] if mark+str(r["id"])==k)
            treated.add(prefix)
        with tempfile.TemporaryDirectory() as temp:
            p=Path(temp)/"roster.json"
            p.write_text(json.dumps({"native_tables":aux}))
            late=check(second,p)
    final={v for v in open_deep if v not in treated}
    for group,stats in zip(read(second)["cases"] if second.is_file() else [],late,strict=True):
        for i in stats["remaining_ids"]:final.add(tuple(group["keys"]+[f"{group['mandated']}:{i}"]))
    print(json.dumps({"world":q.world,"required_marks":first,"later_marks":late,
             "conditional_physical_rejections_requiring_separate_replay":len(physical_rejections),
             "unclassified":sorted(final)},sort_keys=True))
if __name__=="__main__":main()
