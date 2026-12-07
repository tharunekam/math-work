"""Recompile the canonical transfer on the original checked 22-point census."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
BUILD=Path(sys.argv[2]).resolve()
PRIOR=Path(sys.argv[3]).resolve()
PIN="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED={"Classical.choice","propext","Quot.sound"}

def canonical():
    inputs={"ResidualArithmetic":(HERE/"ResidualArithmetic.lean",None),
        "Residual41":(HERE/"Residual41.lean",None),
        "IntervalBridge":(HERE.parent/"extrema/CanonicalBridge.lean",None),
        "SharpResidual":(HERE/"SharpResidual.lean",None),
        "SharpPopulationCases":(HERE/"SharpPopulationCases.lean",None),
        "CountTransfer":(PRIOR/"CountTransfer.lean","2fdd2d3e8bded76cdfc78b65367f4ca7e68cbfb9"),
        "SharpWitness90":(PRIOR/"SharpWitness90.lean","f110a93cb3f9a6164939c5f79bfbc6b514493079"),
        "SharpWitness90Finset":(PRIOR/"SharpWitness90Finset.lean","53e1323c3460c173e070284743c98ca2443a26dd"),
        "Bounds90Finset42":(HERE/"Bounds90Finset42.lean",None)}
    env=os.environ.copy()
    env["LEAN_PATH"]=os.pathsep.join([str(BUILD)]+[str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p])
    commands=[]
    def run(label,*cmd):
        args=["lean",*cmd]
        commands.append(args)
        result=subprocess.run(args,cwd=BUILD,env=env,text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (BUILD/(label+".log")).write_text(result.stdout,encoding="utf-8")
        print(label,result.returncode,result.stdout[-4000:],flush=True)
        result.check_returncode()
        return result.stdout
    version=run("stock","--version").strip()
    assert PIN in version and "4.33.1" in version
    root = json.loads((BUILD/"thinning-upper42.json").read_bytes())
    assert root["exit_status"] == 0 and root["physical_profiles"] == 265779 and root["upper_bound"] == 42 and root["compiler"] == version
    for name,(path,identity) in inputs.items():
        data=path.read_bytes()
        if identity:
            assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==identity
        (BUILD/(name+".lean")).write_bytes(data)
        run(name,"-DwarningAsError=true","-j1","-o",name+".olean",name+".lean")
    names=["Erdos142Interval90.DenseHalves.Global42.exact_twenty_two","Erdos142Interval90.DenseHalves.Global42.upper42",
        "Erdos142Interval90.Remaining.opposite","Erdos142Interval90.Remaining.populations","Erdos142Interval90.remaining_pairs",
        "Erdos142Interval90.Remaining.finish","Erdos142Interval90.opposite_of_exact24",
        "Erdos142Interval90.balanced_at_42","Erdos142Interval90.pairs_at_41",
        "FourAP90.intervalBound_of_count","FourAP90.sharp_example","Erdos142Interval90.finset_le42","Erdos142Interval90.bounds90_le42"]
    (BUILD/"AuditCanonical42.lean").write_text("import Bounds90Finset42\nimport SharpPopulationCases\n"+"".join("#print axioms "+n+"\n" for n in names))
    raw=run("axioms42","--json","AuditCanonical42.lean")
    audit={}
    for line in raw.splitlines():
        m=json.loads(line)
        assert m["severity"]=="information"
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",m["data"].strip())
        assert match and match[1] not in audit
        audit[match[1]]=sorted(v.strip() for v in (match[2] or "").split(",") if v.strip())
        assert set(audit[match[1]])<=ALLOWED
    assert set(audit)==set(names)
    record={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
        "formal_conjectures":os.environ["FC"],"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474",
        "replayed_original_22_census":root,"original_24":json.loads((BUILD/"restored-P24.json").read_bytes()),"commands":commands,"axioms":audit,"lower":40,"upper":42,"exit_status":0}
    (BUILD/"canonical42.receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record),flush=True)
assert sys.argv[1]=="canonical"
canonical()
