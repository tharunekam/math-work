"""Replay the uncaptured signed alternatives of the six-red source cover against only original AP ordinals."""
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
    packet = Path(sys.argv[1]).resolve()
    output = Path(sys.argv[2]).resolve()
    lane = int(sys.argv[3])
    cap = int(sys.argv[4])
    output.mkdir(exist_ok=True,parents=True)
    sys.path.insert(0,str(packet.parent))
    sys.path.insert(0,str(packet.parents[1]/"lean"/"exact87"))
    from verify_ordinal import source_verifier
    from github_checkpoint import publish
    plan=json.loads((packet/"uncaptured-nineteen.json").read_bytes())
    rows=original_rows()
    formula=output/"original.cnf"
    formula.write_text("p cnf 278 21602\n"+"".join(" ".join(map(str,r))+" 0\n" for r in rows))
    assert digest(formula.read_bytes())==plan["original_sha256"]
    verify=source_verifier(formula)
    exe=output/"hit-original"
    subprocess.run(["cc","-std=c11","-O2","-mpopcnt","-Wall","-Wextra",str(packet.parent/"hit_original.c"),"-o",str(exe)],check=True)
    selected=plan["seeds"][lane::2]
    summary=[]
    for entry in selected:
        seed=entry["guard"]; prefix=entry["outer"]; child=entry["choice"]
        raw=output/"current.u16"
        run=subprocess.run([str(exe),str(formula),str(raw),str(cap),*map(str,seed)],capture_output=True,text=True)
        assert run.returncode in (0,10,20),run.stderr
        stamp=dict(outer=prefix,choice=child,guard=seed,exit=run.returncode,stdout=run.stdout,
            exact_original_form_sha256=plan["original_sha256"],source=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],whole_H4_proved=False)
        if run.returncode==20:
            data=raw.read_bytes()
            stamp["verified"]=verify(data,seed)
            assert stamp["verified"]["nodes"]*2==len(data)
            stamp["raw_sha256"]=digest(data)
            buffer=io.BytesIO()
            with zipfile.ZipFile(buffer,"w",zipfile.ZIP_DEFLATED) as z:
                z.writestr("source.u16",data)
            packed=buffer.getvalue()
            stamp["archive_sha256"]=digest(packed)
            body=(json.dumps(stamp,indent=2)+"\n").encode()
            root="research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/global-six-171-192"
            pin=publish(root,"wide/"+str(prefix)+"-"+str(child),{"source.json":body,"witness.zip":packed},
                f"W117 verify original subcase {prefix}/{child} of the six-red cover in {stamp['verified']['nodes']} AP instructions")
            stamp["checkpoint"]=pin
        elif run.returncode==10:
            model=set(map(int,run.stdout.splitlines()[1].split()))
            assert all((abs(y) in model)==(y>0) for y in seed)
            assert all(any((abs(y) in model)==(y>0) for y in row) for row in rows)
            stamp["verified_model"]=sorted(model)
        raw.unlink(missing_ok=True)
        summary.append(stamp)
        print(json.dumps(stamp),flush=True)
        (output/"progress.json").write_text(json.dumps(summary,indent=2)+"\n")
    assert len(summary)==len(selected)
    (output/"complete.json").write_text(json.dumps(summary,indent=2)+"\n")

if __name__=="__main__":
    main()
