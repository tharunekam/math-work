#!/usr/bin/env python3
"""Generate an inactive full16-shard workflow draft; never publish or dispatch it."""
import json
from pathlib import Path

P = "verification/erdos128/session-82f0"
S = P + "/shards/full"
M = P + "/full-source"
H = P + "/harness"
CHECKOUT = "actions/checkout@11d5960a326750d5838078e36cf38b85af677262"
UPLOAD = "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"
SUFFIX = "${{ github.run_id }}-${{ github.run_attempt }}"


def checkout():
    return {"uses": CHECKOUT, "with": {"path": "control", "persist-credentials": False,
        "fetch-depth": 1, "filter": "blob:none", "sparse-checkout-cone-mode": False,
        "sparse-checkout": "\n".join("/" + H + "/" + n for n in ("common.py", "pins.json", "prepare.py", "run.py")) + "\n/" + S + "/" + "\n/" + M + "/"}}


def bind(role):
    return {"name": "Bind immutable plan and exact request", "id": "binding",
            "run": f"python3 -I control/{S}/control.py --repository control --role {role}"}


def fetch():
    return {"name": "Fetch real frozen source base", "run":
            "git -C control fetch --filter=blob:none --depth=1 --no-tags origin '${{ steps.binding.outputs.base }}'"}


def materialize():
    return {"name": "Materialize and authenticate exact local source commit", "run":
            f"python3 -I control/{S}/source.py --repository control --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --output \"$GITHUB_WORKSPACE/e128-source\""}


def prepare():
    return {"name": "Prepare exact upstream compiler and package closure", "run":
            f"python3 -I control/{H}/prepare.py --bootstrap --toolchain-dir \"$RUNNER_TEMP/e12882-toolchain\" --formal-dir \"$RUNNER_TEMP/e12882-formal\" --output \"$GITHUB_WORKSPACE/e128-environment\""}


def upload(name, paths, condition="success()"):
    return {"uses": UPLOAD, "if": condition, "with": {"name": name + "-" + SUFFIX, "path": paths,
            "if-no-files-found": "warn" if condition == "failure()" else "error", "retention-days": 90}}


def failure_paths(proof):
    return "\n".join([proof + "/*.json", proof + "/*.stdout", proof + "/*.stderr", proof + "/SHA256SUMS",
        "e128-environment", "e128-source", "artifact-index.json", "download-report.json", "e128-prerequisite-status.json",
        "control/" + S, *("control/" + H + "/" + n for n in ("run.py", "prepare.py", "common.py", "pins.json"))])


def main():
    shard_steps = [checkout(), bind("${{ matrix.shard }}"), fetch(), materialize(), prepare(),
        {"name": "Unchanged strict source-complete shard replay", "run":
         f"python3 -I control/{H}/run.py --repository control --request 'control/${{{{ steps.binding.outputs.request }}}}' --runtime e128-environment/runtime.json --output \"$GITHUB_WORKSPACE/e128-shard-proof\""},
        {"name": "Authenticate and separate checked objects from raw evidence", "run":
         f"python3 -I control/{S}/bundles.py --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --shard '${{{{ matrix.shard }}}}' --proof e128-shard-proof --environment e128-environment --materialization e128-source --receipt receipt --objects objects"},
        upload("e12882full-receipt-${{ matrix.shard }}", "receipt"),
        upload("e12882full-objects-${{ matrix.shard }}", "objects"),
        upload("e12882full-failure-${{ matrix.shard }}", failure_paths("e128-shard-proof"), "failure()")]
    required = {"name": "Require all16 completed shard gates", "env": {"SHARD_RESULT": "${{ needs.shards.result }}"},
        "run": "python3 -I - <<'PY'\nimport json,os\nfrom pathlib import Path\nr={'shards_result':os.environ['SHARD_RESULT'],'run':os.environ['GITHUB_RUN_ID'],'control_commit':os.environ['GITHUB_SHA'],'whole_domain_binding':True}\nPath('e128-prerequisite-status.json').write_text(json.dumps(r,indent=2)+'\\n')\nif r['shards_result']!='success':\n    raise SystemExit('Final assembly rejected: at least one shard did not complete successfully')\nPY"}
    assembly_steps = [checkout(), required, bind("assembly"), fetch(), materialize(),
        {"name": "Record exact same-run artifact IDs and original ZIP digests", "env": {"GH_TOKEN": "${{ github.token }}"},
         "run": f"python3 -I control/{S}/artifact_index.py --output artifact-index.json"},
        {"name": "Verify original ZIP digests and safely extract bounded bundles", "env": {"GH_TOKEN": "${{ github.token }}"},
         "run": f"python3 -I control/{S}/download_bundles.py --index artifact-index.json --destination bundles --report download-report.json"},
        prepare(),
        {"name": "Authenticate all imports, compile complete branches, donor and four-row literal guard", "run":
         f"python3 -I control/{S}/assemble.py --repository control --plan 'control/${{{{ steps.binding.outputs.plan }}}}' --runtime e128-environment/runtime.json --materialization e128-source --bundles bundles --output \"$GITHUB_WORKSPACE/e128-final-proof\""},
        {"name": "Prepare compact final raw receipt", "run":
         f"python3 -I control/{S}/final_receipt.py --proof e128-final-proof --environment e128-environment --materialization e128-source --objects-output final-objects --artifact-index artifact-index.json --download-report download-report.json --bundles bundles --output final-receipt"},
        upload("e12882full-final-receipt", "final-receipt"),
        upload("e12882full-final-objects", "final-objects"),
        upload("e12882full-final-failure", failure_paths("e128-final-proof"), "failure()")]
    workflow = {"name": "E128 full D1 exact modular verification", "on": {"push": {
        "branches": ["swarm/problem-Erdos128.erdos_128"], "paths": [
            ".github/workflows/erdos128-full-shards-session-82f0.yml", S + "/active.json"]}},
        "permissions": {"contents": "read"},
        "concurrency": {"group": "e128-full-d1-${{ github.sha }}", "cancel-in-progress": False},
        "jobs": {"shards": {"runs-on": "ubuntu-26.04", "timeout-minutes": 120,
            "strategy": {"fail-fast": False, "max-parallel": 16, "matrix": {"shard": [f"s{i:02d}" for i in range(16)]}},
            "steps": shard_steps},
            "assembly": {"needs": "shards", "if": "always()", "runs-on": "ubuntu-26.04", "timeout-minutes": 120,
                "permissions": {"contents": "read", "actions": "read"}, "steps": assembly_steps}}}
    path = Path(__file__).with_name("workflow.draft.json")
    path.write_bytes((json.dumps(workflow, indent=2) + "\n").encode())
    print(json.dumps({"draft": str(path), "live_workflow_written": False, "shards": 16,
                      "full_domain_verification_plan_only": True}))


if __name__ == "__main__":
    main()
