"""Update original E1191 pull metadata, then merge only an eligible exact checked head."""
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
REPO="lefttosolve2/open-math-agents"
FORK="tharunekam/open-math-agents"
BRANCH="batch/erdos1191-bounded-endpoint-w9061602"
HEAD="a67c39dfbb1c1c106afd0db17b4436b79155c866"
ROOT="repos/"+REPO
PR=ROOT+"/pulls/226118"


def api(path,method="GET",body=None):
    command=["gh","api","--method",method,path]
    data=None
    if body is not None:
        command.extend(["--input","-"])
        data=json.dumps(body).encode()
    output=subprocess.run(command,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if output.returncode:
        raise RuntimeError(output.stderr.decode(errors="replace").strip())
    return json.loads(output.stdout)


def read_state():
    return api(PR)


def normalized(body):
    return body.replace("\r\n","\n").rstrip()


def main():
    pr=read_state()
    if pr.get("merged"):
        print(json.dumps({"merged":True,"merge_commit":pr["merge_commit_sha"]}));return
    assert pr["state"]=="open" and not pr["draft"]
    assert pr["base"]["repo"]["full_name"]==REPO and pr["base"]["ref"]=="main"
    assert pr["head"]["repo"]["full_name"]==FORK and pr["head"]["ref"]==BRANCH
    assert api("repos/"+FORK+"/git/ref/heads/"+BRANCH)["object"]["sha"]==HEAD
    trial=api(ROOT+"/git/ref/pull/226118/merge")["object"]["sha"]
    parents=api(ROOT+"/git/commits/"+trial)["parents"]
    assert len(parents)==2 and parents[1]["sha"]==HEAD
    desired=(HERE/"original-author-two-file-body-plus-four-receipts.md").read_text()
    original=(HERE/"original-author-two-file-body-at-142258.md").read_text()
    outcome={"external_pr":pr["html_url"],"checked_fork":HEAD,"trial_merge":trial}
    if normalized(pr["body"])==normalized(desired):
        outcome["metadata"]="already updated"
    elif normalized(pr["body"])==normalized(original):
        try:
            api(PR,"PATCH",{"body":desired})
            refreshed=read_state()
            assert normalized(refreshed["body"])==normalized(desired)
            outcome["metadata"]="updated and read back"
        except RuntimeError as error:
            refreshed=read_state()
            outcome["metadata"]="already updated" if normalized(refreshed["body"])==normalized(desired) else str(error)
    else:
        outcome["metadata"]="preserved newer author edits"
    pr=read_state()
    permission=api(ROOT).get("permissions",{})
    outcome.update(push_access=permission.get("push"),visible_pr_head=pr["head"]["sha"],
                   mergeable=pr["mergeable"],mergeable_state=pr["mergeable_state"])
    if not permission.get("push") or pr["head"]["sha"]!=HEAD or pr["mergeable"] is not True or pr["mergeable_state"]!="clean":
        print(json.dumps(outcome,sort_keys=True));return
    checks=api(ROOT+"/commits/"+HEAD+"/check-runs")
    if any(c["status"]!="completed" or c["conclusion"] not in {"success","neutral","skipped"} for c in checks["check_runs"]):
        outcome["merge"]="upstream checks pending or failed";print(json.dumps(outcome));return
    try:
        result=api(PR+"/merge","PUT",{"sha":HEAD,"merge_method":"squash"})
        outcome["merge_response"]=result
    except RuntimeError as error:
        outcome["merge_error"]=str(error)
    final=read_state()
    outcome["merged"]=final["merged"];outcome["merge_commit"]=final["merge_commit_sha"] if final["merged"] else None
    print(json.dumps(outcome,sort_keys=True))


if __name__=="__main__":
    main()
