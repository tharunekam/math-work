"""Read the fork-owned prior submissions, their actual CI and any file-level merge conflict."""
from hashlib import sha256
import base64
import json
import os
import time
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request,urlopen

UPSTREAM="lefttosolve2/open-math-agents"
FORK="tharunekam/open-math-agents"
TARGETS={177886:"mo-341854",179310:"mo-387302",179759:"mo-503885",193210:"mo-489584"}


def api(repo,path,missing=False):
    for attempt in range(2):
        req=Request(f"https://api.github.com/repos/{repo}/{path}",headers={"User-Agent":"W40-previous-pr-audit","Accept":"application/vnd.github+json"})
        req.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
        try:
            with urlopen(req,timeout=30) as r:
                return json.load(r)
        except HTTPError as err:
            if err.code==404 and missing:
                return None
            if err.code not in (429,500,502,503,504) or attempt==1:
                raise
            time.sleep(3+attempt)


def optional(repo,path,errors):
    try:
        return api(repo,path)
    except (OSError,TimeoutError) as err:
        errors[path]=str(err)
        return None


def main():
    base=api(UPSTREAM,"git/ref/heads/main")["object"]["sha"]
    prj=[]
    for n,problem in TARGETS.items():
        pr=api(UPSTREAM,f"pulls/{n}")
        head=pr["head"]["sha"]
        if pr["head"]["repo"]["full_name"]!=FORK or pr["base"]["ref"]!="main":
            raise ValueError("Unexpected prior PR")
        fn="proofs/"+problem+".lean"
        errors={}
        changed=optional(UPSTREAM,f"pulls/{n}/files?per_page=100",errors)
        # Older open batches can return HTTP 500 when GitHub computes their changed-file list.
        # The PR's one-file count plus the immutable fork commits supply an independent check.
        changed_provenance="PR file list"
        if changed is None:
            tip=optional(FORK,f"commits/{head}",errors)
            changed=(tip or {}).get("files",[])
            changed_provenance="tip diff, independently matched to PR metadata"
        reviews=optional(UPSTREAM,f"pulls/{n}/reviews?per_page=100",errors) or []
        comments=optional(UPSTREAM,f"issues/{n}/comments?per_page=100",errors) or []
        checks=optional(UPSTREAM,f"commits/{head}/check-runs?per_page=100",errors) or {"check_runs":[]}
        status=optional(UPSTREAM,f"commits/{head}/status",errors) or {"statuses":[]}
        endpoint=f"contents/{fn}?ref={head}"
        source=optional(FORK,endpoint,errors)
        if source is None:
            tip_blob=next((f.get("sha") for f in changed if f.get("filename")==fn),None)
            if tip_blob:
                source=optional(FORK,f"git/blobs/{tip_blob}",errors)
        proof=base64.b64decode(source["content"]) if source and source.get("encoding")=="base64" else None
        canonical_known=True
        try:
            canonical=api(UPSTREAM,f"contents/{fn}?ref={base}",True)
        except OSError as err:
            errors["canonical:"+fn]=str(err)
            canonical_known=False
            canonical=None
        changed=[{"filename":f["filename"],"status":f["status"],"sha":f["sha"]} for f in changed]
        clean_addition=(pr["changed_files"]==1 and len(changed)==1 and source is not None
                        and changed[0]=={"filename":fn,"status":"added","sha":source["sha"]}
                        and canonical_known and canonical is None)
        prj.append({"pr":n,"problem":problem,"head":head,"head_branch":pr["head"]["ref"],"state":pr["state"],
                    "merged":pr["merged"],"gitHub_mergeable":pr["mergeable"],"gitHub_mergeable_state":pr["mergeable_state"],
                    "base":base,"files":changed,"files_provenance":changed_provenance,"pr_file_count":pr["changed_files"],"read_errors":errors,"proof_sha256":sha256(proof).hexdigest() if proof is not None else None,
                    "canonical_file_query_succeeded":canonical_known,"canonical_target_git_blob":None if canonical is None else canonical["sha"],
                    "isolated_addition_to_absent_path":clean_addition,
                    "check_runs":[{"name":c["name"],"conclusion":c["conclusion"],"status":c["status"],"url":c["html_url"]} for c in checks["check_runs"]],
                    "commit_statuses":[{"context":s["context"],"state":s["state"]} for s in status["statuses"]],
                    "reviews":[{"id":r["id"],"state":r["state"],"author":r["user"]["login"]} for r in reviews],
                    "comments":[{"url":c["html_url"],"author":c["user"]["login"],"excerpt":c["body"][:750]} for c in comments]})
        print("W40_PRIOR_PR="+json.dumps(prj[-1],separators=(",",":")),flush=True)
    out={"base":base,"run":os.environ["GITHUB_RUN_ID"],"revision":os.environ["GITHUB_SHA"],"pull_requests":prj}
    Path("prior-submissions.json").write_text(json.dumps(out,indent=2)+"\n")
    print("W40_PRIOR_SUBMISSIONS="+json.dumps(out,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
