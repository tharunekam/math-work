"""Append read-only Lean dependency reporting to the nine exact previously checked sources."""
from pathlib import Path
from hashlib import sha256
import json
import sys

packet, collector_path = map(Path, sys.argv[1:3])
digest = lambda data: sha256(data).hexdigest()
request_path = packet / "probe_request.json"
request_bytes = request_path.read_bytes()
assert digest(request_bytes) == "3ac697cd9a4f444bc2b767749218ec0a2afb330a6b74dc0ab850b47a6a51ef2e"
request = json.loads(request_bytes)
collector = collector_path.read_bytes()
assert digest(collector) == "e94052bec28a5556fe776555d872aa031fb565b5576efab2564fc79d4e36b7e6"
original = {**request["research_modules"], "probe.lean": request["source_sha256"]}
assert len(original) == 9
for name, expected in original.items():
    path = packet / name
    data = path.read_bytes()
    assert digest(data) == expected, name
    path.write_bytes(data + collector)
    if name == "probe.lean":
        request["source_sha256"] = digest(path.read_bytes())
    else:
        request["research_modules"][name] = digest(path.read_bytes())
request["purpose"] = "Measure the exact declaration closure and source byte floor of the complete unconditional theorem in the native checked kernel environment."
request_path.write_text(json.dumps(request, indent=2) + "\n")
print(json.dumps({"all_nine_originals_verified":original}, sort_keys=True))
