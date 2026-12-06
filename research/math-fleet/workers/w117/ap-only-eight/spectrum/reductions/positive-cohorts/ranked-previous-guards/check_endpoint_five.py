"""Resume remaining genuine original AP branches and retain raw checked preorders with the run."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

packet, roster_path, output = (Path(p).resolve() for p in sys.argv[1:4])
lane, lanes, cap = map(int,sys.argv[4:])
sys.path.insert(0,str(packet))
sys.path.insert(0,str(packet.parent))
from check_cases import original_rows, check_rup
from verify_ordinal import source_verifier

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(path,data):
    path.write_text(json.dumps(data,indent=2)+"\n")

cohort=packet/"endpoint-five"
plan=json.loads((cohort/"remaining.json").read_bytes())
past={}
roster_data=roster_path.read_bytes()
assert digest(roster_data)==plan["canonical_roster_sha256"]
roster=json.loads(roster_data)
output.mkdir(parents=True,exist_ok=True)
rows=original_rows()
formula=output/"original.cnf"
formula.write_text("p cnf 278 21602\n"+"".join(" ".join(map(str,c))+" 0\n" for c in rows))
assert digest(formula.read_bytes())==plan["original_sha256"]
verify=source_verifier(formula)
first=plan["root"]
assert plan["case"] == 0 and plan["guard"] == first["seed"] == roster[0]
check_rup(rows+[[-v for v in g] for g in first["children"]],[-v for v in roster[0]],first["join"]["hints"])
done=[]
for item in plan["plans"][lane::lanes]:
    case=item["id"]
    guard=first["children"][first["order"].index(case)]
    assert item["canonical_guard"]==guard
    seed=item["signed_seed"]
    assert seed==guard+item["derived_facts"]
    pool=rows+[r["row"] for r in item["needed_previously_proved"]]
    proofs=[]
    for i,child in enumerate(item["children"]):
        choice=item["choice_order"][i]
        assert child==seed+[-x for x in item["choice_order"][:i]]+[choice]
        record=past.get((case,choice))
        if record is not None:
            assert record["guard"]==child
            if record["status"]=="excluded":
                assert record.get("checkpoint") and record["verified"]["nodes"]==record["words"]
        else:
            tmp=output/"current.u16"
            cp=subprocess.run(["node", str(packet/"ranked_search.cjs"), str(formula), json.dumps(child),str(cap),str(tmp)],check=True,capture_output=True,text=True)
            result=json.loads(cp.stdout)
            record=dict(id=case,choice=choice,guard=child,source=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],**result)
            if record["status"]=="excluded":
                raw=tmp.read_bytes()
                record["verified"]=verify(raw,child)
                assert len(raw)==2*record["words"]==2*record["verified"]["nodes"]
                record["raw_sha256"]=digest(raw)
                name=f"{case}-{choice}.zip"
                with zipfile.ZipFile(output/name,"w",zipfile.ZIP_DEFLATED) as archive:
                    archive.writestr("source.u16",raw)
                record["member"]=name
                record["archive_sha256"]=digest((output/name).read_bytes())
            elif record["status"]=="model":
                positive=set(record["model"])
                assert all((abs(x) in positive)==(x>0) for x in child)
                assert all(any((abs(x) in positive)==(x>0) for x in row) for row in rows)
            else:
                assert record["status"]=="bounded"
            tmp.unlink(missing_ok=True)
        print(json.dumps(record),flush=True)
        proofs.append(record)
        pool.append([-x for x in child])
        write(output/f"{case}-progress.json",proofs)
    complete=all(p["status"]=="excluded" for p in proofs)
    result=dict(canonical_case=0,outer_choice=case,guard=guard,records=proofs,complete=complete,whole_H4_proved=False)
    if complete:
        check_rup(pool,[-x for x in guard],item["complete_hints"])
        result["original_positive_hints"]=item["complete_hints"]
        result["prior_rows"]=item["needed_previously_proved"]
    done.append(result)
    write(output/"complete.json",done)
    print("canonical-zero-original-option",case,complete,flush=True)
