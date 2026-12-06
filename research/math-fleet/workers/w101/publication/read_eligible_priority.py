"""Read the upstream signed and pull-request queues for the eligible intake paths."""
import importlib.util
import json
from pathlib import Path
from urllib.parse import urlencode

root = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("publisher", Path("publisher/tools/oma_publish.py"))
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)
audit = json.loads((root / "intake-canonical-99fadacd.json").read_text())
paths = sorted(row["path"] for row in audit["absent"]
               if row["presentPrerequisite"] or row["prerequisite"] is None)
assert len(paths) == len(set(paths)) == 72
receipt = {"manifest": audit["manifest"], "audited_main": audit["upstream"],
           "observed_at": publisher.timestamp(), "paths": paths, "requests": []}
for offset in range(0, len(paths), 12):
    group = paths[offset:offset + 12]
    for endpoint in ("queue", "pending"):
        args = {"view": "earliest", "paths": ",".join(group)}
        if endpoint == "pending":
            args["by"] = publisher.OWNER
        route = "/api/" + endpoint + "?" + urlencode(args)
        status, result = publisher.site_request(route)
        if status != 200 or not isinstance(result.get("earliest"), dict):
            raise RuntimeError(f"{endpoint} returned HTTP {status} for group {offset}")
        if endpoint == "queue" and result.get("live") is not True:
            raise RuntimeError("The signed intake is not reporting live status")
        receipt["requests"].append({"endpoint": endpoint, "offset": offset,
            "received_at": publisher.timestamp(), "status": status, "response": result})
Path("priority.json").write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
print("PUBLIC_PRIORITY_RESULT " + json.dumps(receipt, separators=(",", ":")))
