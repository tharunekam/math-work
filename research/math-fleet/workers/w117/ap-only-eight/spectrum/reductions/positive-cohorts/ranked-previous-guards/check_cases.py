"""Prove actual remaining historical guards by one original AP split and verify every positive source preorder."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_rup(rows, row, hints):
    fixed = {-x for x in row}
    for offset, h in enumerate(hints):
        clause = rows[h-1]
        assert h > 0 and not any(x in fixed for x in clause)
        live = [x for x in clause if -x not in fixed]
        if not live:
            assert offset == len(hints)-1
            return
        assert len(live) == 1
        fixed.add(live[0])
    raise ValueError("no final conflict")


def original_rows():
    triples = [[-a, -(a+d), -(a+2*d)] for d in range(1, 139) for a in range(1,279-2*d)]
    progressions = [[a+k*d for k in range(17)] for d in range(1,18) for a in range(1,279-16*d)]
    endpoints = [[-(279-2*d), -(279-d)] for d in range(1,140)]
    return triples + progressions + endpoints + [[-278], [-277], list(range(262,277))]



def main():
    packet, roster_path, output = (Path(x).resolve() for x in sys.argv[1:4])
    lane, lanes, cap = map(int,sys.argv[4:7])
    output.mkdir(parents=True,exist_ok=True)
    sys.path.insert(0,str(packet.parent))
    sys.path.insert(0,str(packet.parents[1]/"lean"/"exact87"))
    from verify_ordinal import source_verifier
    from github_checkpoint import publish
    cohort = os.environ.get("W117_COHORT", "")
    if cohort not in {"", "remaining-24"}:
        raise ValueError("unknown original guard cohort")
    manifest=json.loads((packet/cohort/"remaining.json").read_bytes())
    roster_body=roster_path.read_bytes()
    assert digest(roster_body)==manifest["canonical_roster_sha256"]
    roster=json.loads(roster_body)
    rows=original_rows()
    formula=output/"original.cnf"
    formula.write_text("p cnf 278 21602\n"+"".join(" ".join(map(str,c))+" 0\n" for c in rows))
    assert digest(formula.read_bytes())==manifest["original_sha256"]
    verify=source_verifier(formula)
    runner=packet/"ranked_search.cjs"
    status=[]
    for task in manifest["plans"][lane::lanes]:
        key=task["id"]
        assert task["canonical_guard"]==roster[key]
        seed=task["signed_seed"]
        assert seed==task["canonical_guard"]+task["derived_facts"]
        pool=rows+[x["row"] for x in task["needed_previously_proved"]]
        support=[]
        for j,child in enumerate(task["children"]):
            value=task["choice_order"][j]
            assert child==seed+[-x for x in task["choice_order"][:j]]+[value]
            data=output/"current.u16"
            run=subprocess.run(["node",str(runner),str(formula),json.dumps(child),str(cap),str(data)],check=True,capture_output=True,text=True)
            result=json.loads(run.stdout)
            rec={"id":key,"choice":value,"guard":child,**result}
            if result["status"]=="excluded":
                raw=data.read_bytes()
                out=verify(raw,child)
                assert out["nodes"]==result["words"]==len(raw)//2
                rec.update(verified=out,raw_sha256=digest(raw),source=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"])
                b=io.BytesIO()
                with zipfile.ZipFile(b,"w",zipfile.ZIP_DEFLATED) as z:
                    z.writestr("source.u16",raw)
                packed=b.getvalue()
                rec["archive_sha256"]=digest(packed)
                body=(json.dumps(rec,indent=2)+"\n").encode()
                prefix="research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/ranked-previous-guards"
                if cohort:
                    prefix += "/" + cohort
                rec["checkpoint"]=publish(prefix,f"checked/{key}/{value}",{"source.json":body,"witness.zip":packed},f"W117 replay original child {key}/{value}, {out['nodes']} AP words")
                data.unlink()
            elif result["status"]=="model":
                model=set(result["model"])
                assert all((abs(x) in model)==(x>0) for x in child)
                assert all(any((abs(x) in model)==(x>0) for x in c) for c in rows)
                rec["verified_model"]=sorted(model)
                (output/f"model-{key}-{value}.json").write_text(json.dumps(rec,indent=2)+"\n")
            else:
                assert result["status"]=="bounded"
            support.append(rec)
            print(json.dumps(rec),flush=True)
            pool.append([-v for v in child])
        complete=all(x["status"]=="excluded" for x in support)
        summary={"id":key,"exact_guard":roster[key],"children":support,"complete":complete,"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"whole_H4_proved":False}
        if complete:
            closure=[-v for v in roster[key]]
            check_rup(pool,closure,task["complete_hints"])
            summary["positive_RUP_hints"]=task["complete_hints"]
            summary["prior_rows"]=task["needed_previously_proved"]
        status.append(summary)
        (output/f"case-{key}.json").write_text(json.dumps(summary,indent=2)+"\n")
        print("complete-original-guard",key,complete,flush=True)
    (output/"summary.json").write_text(json.dumps(status,indent=2)+"\n")

if __name__=="__main__":
    main()
