"""Continue queued W844 checks on a single native Windows runner and reuse one Mathlib cache."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROUTES = json.loads('''{"47603454369":{"sha":"59bdfc5a4026f040d75d8f6dea8fea8ea4a2a706","path":".github/workflows/w844-signed-receipts.yml","modules":[]},"47603357135":{"sha":"bf600f24d52e405189288fd686ae9a8832125d3f","path":".github/workflows/w844-meissel-rows.yml","modules":["BoundedMeissel","Wheel30030","InitialRoughRows"]},"47600355534":{"sha":"395a5bfac50fefd690988de7e89ce84405e90876","path":".github/workflows/w844-rough-rank.yml","modules":["RoughRank"]},"47604532762":{"sha":"bb0110ad2774c9b60be8d4a192cd020380c88656","path":".github/workflows/w844-segment-rank.yml","modules":["SegmentDonor","SegmentedRank"]},"47605127084":{"sha":"d0f7e1449a7977f29e82ba5c86bba028156563fd","path":".github/workflows/w844-predecessor-ranks.yml","modules":["BoundedMeissel","SegmentDonor","PredecessorRanks"]},"47606479710":{"sha":"86bff43260e17a5ae2c01ffc1097135fcac8108f","path":".github/workflows/w844-weighted-blocks.yml","modules":["SegmentDonor","WeightedBlock"]},"47607680531":{"sha":"116583749305e2a7962759fc9470691b2c0ff143","path":".github/workflows/w844-first-rough-rows.yml","modules":["RowEvents","SegmentDonor","SegmentedRank","HardRows"]},"47608019163":{"sha":"aeafa36e0a65e05145cfb382c71cc0e7ee1cf30c","path":".github/workflows/w844-signed-stages.yml","modules":["SignedStages"]}}''')
ROOT = Path(__file__).resolve().parent
RESULT = Path(os.environ["GITHUB_WORKSPACE"]) / "results"
ORDER = ["BoundedMeissel", "RoughRank", "BalancedRank", "RowEvents", "SignedStages", "SegmentDonor",
         "PredecessorRanks", "WeightedBlock", "Wheel30030", "InitialRoughRows", "SegmentedRank", "HardRows"]
NEEDS = {"BalancedRank": ["RoughRank"], "InitialRoughRows": ["Wheel30030", "BoundedMeissel"], "PredecessorRanks": ["BoundedMeissel", "SegmentDonor"],
         "WeightedBlock": ["SegmentDonor"], "SegmentedRank": ["SegmentDonor"], "HardRows": ["SegmentedRank", "RowEvents"]}


def take_if_queued(run, route):
    endpoint = "repos/tharunekam/math-work/actions/runs/" + run
    def current():
        view = json.loads(subprocess.check_output(["gh", "api", endpoint], text=True))
        if (view["head_sha"], view["head_branch"], view["path"]) != (route["sha"], "research/math-fleet/w844", route["path"]):
            raise RuntimeError("Unexpected predecessor identity")
        return view
    before = current()
    if before["status"] != "queued":
        return False, [before["status"], before.get("conclusion")]
    cancel = subprocess.run(["gh", "api", "--method", "POST", endpoint + "/cancel"], capture_output=True)
    last = current()
    for _ in range(30):
        if last["status"] == "completed":
            break
        time.sleep(1)
        last = current()
    ours = cancel.returncode == 0 and last.get("conclusion") == "cancelled"
    return ours, [before["status"], last["status"], last.get("conclusion"), cancel.returncode]


def acquire(ledger):
    RESULT.mkdir(exist_ok=True)
    states, modules = {}, set()
    for run, route in ROUTES.items():
        if ledger != (not route["modules"]):
            continue
        try:
            taken, record = take_if_queued(run, route)
        except (OSError, ValueError, subprocess.CalledProcessError, RuntimeError) as exc:
            states[run] = {"taken": False, "error": str(exc)}
        else:
            states[run] = {"taken": taken, "readback": record}
            if taken:
                modules.update(route["modules"])
        journal = "ledger" if ledger else "modules"
        (RESULT / ("takeover-progress-" + journal + ".json")).write_text(json.dumps(states, indent=2))
    receipt = {"predecessors": states, "modules": [m for m in ORDER if m in modules]}
    name = "ledger" if ledger else "modules"
    (RESULT / ("takeover-" + name + ".json")).write_text(json.dumps(receipt, indent=2))
    print("W844_TAKEOVER", name, json.dumps(receipt), flush=True)
    if ledger and any(v["taken"] for v in states.values()):
        cli = ROOT.parent.parent / "publication" / "check_signed_receipts.py"
        with (RESULT / "signed-ledger.log").open("wb") as out:
            proc = subprocess.run([sys.executable, str(cli)], stdout=out, stderr=subprocess.STDOUT)
        print((RESULT / "signed-ledger.log").read_text(encoding="utf-8", errors="replace"), flush=True)
        (RESULT / "signed-ledger.exit").write_text(str(proc.returncode))
        return proc.returncode
    return 0


def check(selected=None):
    if selected:
        unknown = set(selected) - set(ORDER)
        if unknown:
            raise ValueError(f"Unknown modules: {sorted(unknown)}")
        acquired = [module for module in ORDER if module in selected]
        for module in acquired:
            if not set(NEEDS.get(module, [])) <= set(acquired):
                raise ValueError("Missing requested dependency for " + module)
    else:
        acquired = json.loads((RESULT / "takeover-modules.json").read_text())["modules"]
    statuses = {}
    for name in acquired:
        blocked = [d for d in NEEDS.get(name, []) if statuses.get(d) != 0]
        if blocked:
            print("W844_DEPENDENCY", name, blocked, flush=True)
            statuses[name] = None
            continue
        result = subprocess.run([sys.executable, str(ROOT / "check_modules.py"), str(RESULT/name), name])
        statuses[name] = result.returncode
        print("W844_MODULE_EXIT", name, result.returncode, flush=True)
    (RESULT / "module-status.json").write_text(json.dumps(statuses, indent=2))
    return int(any(i != 0 for i in statuses.values()))


if __name__ == "__main__":
    mode = sys.argv[1]
    sys.exit(check(sys.argv[2:]) if mode == "check" else acquire(mode == "ledger"))
