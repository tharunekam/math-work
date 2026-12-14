#!/usr/bin/env python3
"""Generate an inactive24-shard full original D2 workflow draft."""
import argparse
import json
from pathlib import Path

P="verification/erdos128/session-46fb"
S=P+"/shards/full-d2"
H=P+"/harness"
CHECKOUT="actions/checkout@11d5960a326750d5838078e36cf38b85af677262"
UPLOAD="actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"
SUFFIX="${{ github.run_id }}-${{ github.run_attempt }}"
WORKFLOW=".github/workflows/erdos128-d2-full-session-46fb.yml"

def checkout(write=False):
    return {"uses":CHECKOUT,"with":{"path":"control","persist-credentials":write,"fetch-depth":1,
        "filter":"blob:none","sparse-checkout-cone-mode":False,"sparse-checkout":"/"+H+"/\n/"+S+"/"}}

def bind(role):
    return {"name":"Bind immutable full D2 plan and request","id":"binding",
        "run":f"python3 -I control/{S}/control.py --repository control --role {role}"}

def fetch():
    return {"name":"Fetch exact frozen source archive base",
        "run":"git -C control fetch --filter=blob:none --depth=1 --no-tags origin '${{ steps.binding.outputs.base }}'"}

def materialize():
    return {"name":"Materialize exact source Git objects without changing refs",
        "run":f"python3 -I control/{S}/source.py --repository control --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --output \"$GITHUB_WORKSPACE/e128-full-d2-source\""}

def prepare():
    return {"name":"Prepare exact official Lean and Mathlib closure",
        "run":f"python3 -I control/{H}/prepare.py --bootstrap --toolchain-dir \"$RUNNER_TEMP/e128-full-d2-toolchain\" --formal-dir \"$RUNNER_TEMP/e128-full-d2-formal\" --output \"$GITHUB_WORKSPACE/e128-full-d2-environment\""}

def upload(name,path,condition="success()"):
    return {"uses":UPLOAD,"if":condition,"with":{"name":name+"-"+SUFFIX,"path":path,
        "if-no-files-found":"warn" if condition=="failure()" else "error","retention-days":90}}

def failure_paths(proof):
    return "\n".join([proof+"/*.json",proof+"/*.stdout",proof+"/*.stderr",proof+"/SHA256SUMS",
        proof+"/objects/**/*.lean","e128-full-d2-environment","e128-full-d2-source",
        "artifact-index.json","download-report.json","prerequisites.json",
        "control/"+S+"/*.py","control/"+S+"/requests","control/"+S+"/plans",
        *("control/"+H+"/"+n for n in ("run.py","prepare.py","common.py","schema.py","contracts.py",
                                      "pins.json","originals.json","compact14.json"))])

def workflow():
    shards=[checkout(),bind("${{ matrix.shard }}"),fetch(),materialize(),prepare(),
        {"name":"Unchanged strict synchronous leaf shard verifier","run":
         f"python3 -I control/{H}/run.py --repository control --request 'control/${{{{ steps.binding.outputs.request }}}}' --runtime e128-full-d2-environment/runtime.json --output \"$GITHUB_WORKSPACE/e128-full-d2-shard-proof\""},
        {"name":"Authenticate raw gates and separate checked objects","run":
         f"python3 -I control/{S}/bundles.py --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --shard '${{{{ matrix.shard }}}}' --proof e128-full-d2-shard-proof --environment e128-full-d2-environment --materialization e128-full-d2-source --receipt receipt --objects objects"},
        upload("e12846fulld2-receipt-${{ matrix.shard }}","receipt"),
        upload("e12846fulld2-objects-${{ matrix.shard }}","objects"),
        upload("e12846fulld2-failure-${{ matrix.shard }}",failure_paths("e128-full-d2-shard-proof"),"failure()")]
    required={"name":"Require all24 completed shard gates","env":{"SHARD_RESULT":"${{ needs.shards.result }}"},
        "run":"python3 -I - <<'PY'\nimport json,os\nfrom pathlib import Path\nr={'shards_result':os.environ['SHARD_RESULT'],'run':os.environ['GITHUB_RUN_ID'],'attempt':os.environ['GITHUB_RUN_ATTEMPT'],'control_commit':os.environ['GITHUB_SHA']}\nPath('prerequisites.json').write_text(json.dumps(r,indent=2)+'\\n')\nif r['shards_result']!='success':raise SystemExit('Final assembly rejected: a shard did not complete successfully')\nPY"}
    final=[checkout(),required,bind("assembly"),fetch(),materialize(),
        {"name":"Bind exact same-run artifact IDs and original ZIP digests","env":{"GH_TOKEN":"${{ github.token }}"},
         "run":f"python3 -I control/{S}/artifact_index.py --output artifact-index.json"},
        {"name":"Verify bounded original ZIPs and extract exact bundles","env":{"GH_TOKEN":"${{ github.token }}"},
         "run":f"python3 -I control/{S}/download_bundles.py --index artifact-index.json --destination bundles --report download-report.json"},
        prepare(),
        {"name":"Authenticate imports and verify original donor and row endpoints","run":
         f"python3 -I control/{S}/assemble.py --repository control --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --request 'control/${{{{ steps.binding.outputs.request }}}}' --runtime e128-full-d2-environment/runtime.json --materialization e128-full-d2-source --bundles bundles --artifact-index artifact-index.json --download-report download-report.json --output \"$GITHUB_WORKSPACE/e128-full-d2-final-proof\""},
        {"name":"Reauthenticate and preserve final raw proof evidence","run":
         f"python3 -I control/{S}/final_receipt.py --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --proof e128-full-d2-final-proof --environment e128-full-d2-environment --materialization e128-full-d2-source --bundles bundles --artifact-index artifact-index.json --download-report download-report.json --output final-receipt --objects-output final-objects"},
        upload("e12846fulld2-final-receipt","final-receipt"),
        upload("e12846fulld2-final-objects","final-objects"),
        upload("e12846fulld2-final-failure",failure_paths("e128-full-d2-final-proof"),"failure()")]
    archive=[checkout(True),{"name":"Persist original raw receipt ZIPs in owned Git paths",
        "env":{"GH_TOKEN":"${{ github.token }}"},
        "run":f"python3 -I control/{S}/persist_receipts.py --repository control"}]
    return {"name":"E128 original D2 full exact modular verification",
        "on":{"push":{"branches":["swarm/problem-Erdos128.erdos_128"],"paths":[WORKFLOW,S+"/active.json"]}},
        "permissions":{"contents":"read"},"concurrency":{"group":"e128-original-d2-full-${{ github.sha }}","cancel-in-progress":False},
        "jobs":{"shards":{"runs-on":"ubuntu-26.04","timeout-minutes":180,
            "strategy":{"fail-fast":False,"max-parallel":24,"matrix":{"shard":[f"s{i:02d}" for i in range(24)]}},
            "steps":shards},
          "assembly":{"needs":"shards","if":"always()","runs-on":"ubuntu-26.04","timeout-minutes":180,
            "permissions":{"contents":"read","actions":"read"},"steps":final},
          "archive":{"needs":["shards","assembly"],"if":"always()","runs-on":"ubuntu-26.04","timeout-minutes":30,
            "permissions":{"contents":"write","actions":"read"},"steps":archive}}}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--output",type=Path,required=True);a=p.parse_args()
    if a.output.exists():raise ValueError("Refuse to replace an existing workflow draft")
    with a.output.open("x",encoding="utf8") as stream:stream.write(json.dumps(workflow(),indent=2)+"\n")
    print(json.dumps({"draft":str(a.output),"workflow_activated":False,"shards":24,"registered_stock_verdict":None}))

if __name__=="__main__":main()

