"""Resume remaining W102 sample-323 marked ancestors after its first hosted run."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("original", HERE / "hosted-run.py")
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
EARLIER = 47580815484
DRIVER = "1b6e5ac16f66cf4ef4a8a8b2813b2019984a98ef"
INDEX = "fd1d88b63e4a5eaaee4baba547589dd0897f88db"
WORKFLOW = Path(".github/workflows/w102-resume-open-marked-native.yml")

def required(condition, message):
    if not condition:
        raise ValueError(message)

def safe_request():
    required(os.environ.get("GITHUB_REPOSITORY") == old.REPOSITORY and
             os.environ.get("GITHUB_REF") == "refs/heads/" + old.BRANCH, "incorrect branch")
    sha = os.environ["GITHUB_SHA"]
    directory = old.REL / "resume-requests"
    changed = old.git("diff", "--name-only", "--diff-filter=A", sha+"^", sha,"--",directory).decode().splitlines()
    required(len(changed) == 1 and re.fullmatch(re.escape(str(directory)) + r"/[a-z0-9-]+\.json", changed[0]), "one new request required")
    req = json.loads(old.git("show", sha+":"+changed[0]))
    required(req["previous_run"] == EARLIER and req["scientific_input"] == old.PIN and req["roster"] == old.ROSTER, "incorrect source")
    for key,path in (("driver",old.REL/"resume-marked.py"), ("workflow",WORKFLOW)):
        required(hashlib.sha256(old.git("show",sha+":"+str(path))).hexdigest()==req["sha256"][key], "control-file digest differs")
    old.git("fetch","--quiet","--no-tags","--depth=1","origin",DRIVER)
    required((HERE/"hosted-run.py").read_bytes()==old.git("show",DRIVER+":"+str(old.REL/"hosted-run.py")), "original runner changed")
    pin=req["completed_checkpoint"]
    required(re.fullmatch(r"[0-9a-f]{40}",pin), "invalid checkpoint")
    old.git("fetch","--quiet","--no-tags","--depth=1","origin",pin)
    saved=json.loads(old.git("show",pin+":"+str(old.REL/"roster.json")))
    permitted=set(saved["new_complete_marked_membership_screen_order"][8:])
    cases=req["signed_secondaries"]
    required(cases==sorted(set(cases)) and cases and set(cases)<=permitted, "unexpected or duplicate secondary")
    return req

def old_packet(head,name,case):
    raw=old.contents(head,old.CAP/"hosted-76/results"/name)
    if raw is None:
        return None
    wrap=json.loads(raw)
    data=zlib.decompress(base64.b64decode(wrap["json_zlib_base64"],validate=True))
    required(hashlib.sha256(data).hexdigest()==wrap["raw_sha256"],"corrupt predecessor packet")
    value=json.loads(data)
    required(value["specimen"]==323 and value["signed_secondary"]==case and
             value["condition"]==[[27,10],[19,case]],"incorrect predecessor condition")
    return value

def proven_exhaustion(head,case):
    name=f"secondary-{case}"
    result=old_packet(head,name+"-result.json",case)
    if result is None:
        return False
    if result.get("exhausted") is True:
        return result.get("residual")==0 and re.fullmatch(r"[0-9a-f]{40}",str(result.get("source",""))) is not None
    outcome=result.get("outcome")
    if outcome not in {"all third placements excluded","empty mandatory support"}:
        return False
    pair=old_packet(head,name+"-pair.json",case)
    required(pair is not None and pair["input_index"]==result["input_index"]==INDEX, "missing matching pair packet")
    support=result["smallest_support"]
    domains={s:options for s,_,options in pair["physical"]["domains"]}
    ids=result["signed_children"]
    required(support==pair["smallest_support"] and ids==pair["signed_children"]==domains[support] and
             len(set(ids))==len(ids), "third support coverage mismatch")
    if outcome=="empty mandatory support":
        required(ids==[], "claimed empty support has options")
        return True
    terminal=result["third_outcomes"]
    required(ids and len(terminal)==len(ids),"incorrect third partition")
    for i,reason in zip(ids,terminal):
        row=old_packet(head,f"{name}-third-{support}-{i}.json",case)
        required(row and row["input_index"]==INDEX and row["third"]==[support,i] and row["outcome"]==reason,
                 "missing checked third choice")
        if reason=="empty mandatory fourth support":
            q={s:opts for s,_,opts in row["physical"]["domains"]}
            required(row["signed_fourth_choices"]==q[row["smallest_support"]]==[], "missing empty fourth support")
        elif reason=="physical contradiction":
            required(any(s.get("contradiction") for s in row["stages"]),"missing physical contradiction witness")
        else:
            raise ValueError("Unrecognized terminal outcome: "+reason)
    return True

def needed(head,case):
    known=old.contents(head,old.REL/f"secondary-{case}.json")
    if known is not None:
        old.validate(known,case)
        return False
    return not proven_exhaustion(head,case)

def main():
    req=safe_request()
    prior=json.loads(subprocess.check_output(["gh","api",f"repos/{old.REPOSITORY}/actions/runs/{EARLIER}"]))
    required(prior["head_branch"]==old.BRANCH and prior["status"]=="completed",
             "the first run still owns its cases")
    head=old.branch_head()
    if sys.argv[1]=="plan":
        pinned=req["completed_checkpoint"]
        cases=[i for i in req["signed_secondaries"] if needed(pinned,i) and needed(head,i)]
        with open(os.environ["GITHUB_OUTPUT"],"a") as out:
            print("cases="+json.dumps(cases,separators=(",",":")),file=out)
        return
    case=int(sys.argv[2])
    required(sys.argv[1]=="case" and case in req["signed_secondaries"],"unreserved case")
    if not needed(req["completed_checkpoint"],case) or not needed(head,case):
        return
    with tempfile.TemporaryDirectory() as tmp:
        scratch=Path(tmp)
        old.git("fetch","--quiet","--no-tags","--depth=1","origin",old.PIN)
        for item in old.INPUTS:
            target=old.CAP/item
            dest=scratch/target
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(old.git("show",old.PIN+":"+str(target)))
        output=scratch/"results"
        subprocess.run(["node","--max-old-space-size=900",str(scratch/old.CLI),str(case),str(output)],check=True,timeout=360)
        old.save(case,(output/f"secondary-{case}.json").read_bytes(),[case],scratch)
if __name__=="__main__":
    main()
