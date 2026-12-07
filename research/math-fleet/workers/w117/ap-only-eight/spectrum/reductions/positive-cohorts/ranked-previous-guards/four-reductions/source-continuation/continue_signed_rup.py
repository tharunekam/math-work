"""Continue an actual bounded two-stage original signed proof without dropping earlier learned rows."""
import argparse
import json
import shutil
import subprocess
from pathlib import Path
from resume_learned import checkpoint,sha
from run_signed_rup import run_logs,original
from check_original_positive import check

def main():
    p=argparse.ArgumentParser()
    p.add_argument("case",type=Path)
    p.add_argument("cadical",type=Path)
    p.add_argument("export",type=Path)
    p.add_argument("--cap",type=int,required=True)
    a=p.parse_args()
    r=a.case
    prev=json.loads((r/"outcome.json").read_text())
    assert not prev["complete"] and prev["second_returned"]==0
    assert sha(a.cadical)==prev["producer_binary_sha256"]
    assert (r/"original.cnf").read_bytes()==original()
    assert sha(r/"first.lrat")==prev["first_lrat_sha256"] and sha(r/"second.lrat")==prev["second_lrat_sha256"]
    checkpoint(r/"resumed.cnf",r/"second.lrat",r/"third-input.cnf",r/"third-warm.json",7500)
    seed=prev["guard"];meta=json.loads((r/"third-warm.json").read_text())
    assert prev["restart"]["resumed_input_sha256"]==meta["input_sha256"]
    result=run_logs([a.cadical,"--lrat","--no-binary","-c",str(a.cap),r/"third-input.cnf",r/"third.lrat"],r/"third.log")
    prev.update(third_returned=result,third_budget=a.cap,third_lrat_sha256=sha(r/"third.lrat"),
                third_warm=meta)
    if result==20:
        s=prev["restart"];n=21602+len(seed)
        for name,selected in [("selected1.ids",s["selected_prior_lrat_ids"]),("selected2.ids",meta["selected_prior_lrat_ids"])]:
            (r/name).write_text(" ".join(map(str,selected))+"\n")
        assert s["input_rows"]==n and meta["input_rows"]==n+s["selected_count"]
        for label,initial,first,selected,second in [("two-three",meta["input_rows"],"second.lrat","selected2.ids","third.lrat"),
                                                  ("all-three",n,"first.lrat","selected1.ids","two-three.lrat")]:
            run_logs([r/"stitch_conditional",initial,r/first,r/selected,r/second,r/(label+".lrat")],r/(label+".log"))
        lifted=r/"original-three-global.lrat";truth=r/"third-original.json"
        run_logs([r/"lift_original",r/"original.cnf",r/"all-three.lrat",lifted,r/"third-global.cnf",0,*seed],r/"third-lift.log")
        check(r/"original.cnf",lifted,truth)
        cert=json.loads(truth.read_text())
        assert set(cert["final_derived_clause"])<=set(-x for x in seed)
        archive=a.export/(r.name+"-three.lrat.gz")
        with archive.open("wb") as out:subprocess.run(["gzip","-3","-n","-c",str(lifted)],stdout=out,check=True)
        prev.update(complete=True,original_only=cert,compressed_sha256=sha(archive),compressed_bytes=archive.stat().st_size)
    a.export.mkdir(exist_ok=True,parents=True)
    (a.export/(r.name+"-third.json")).write_text(json.dumps(prev,indent=2)+"\n")
    print(r.name,"third",result,prev.get("complete"),prev.get("original_only",{}).get("proof_sha256"),flush=True)
if __name__=="__main__":main()
