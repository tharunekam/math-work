from pathlib import Path
import base64
import datetime
import gzip
import hashlib
import json
import platform
import subprocess

transfer = Path("/tmp/w50-c11-compact")
manifest = json.loads("{\"schema\":1,\"part_count\":4,\"base64_characters\":27660,\"base64_sha256\":\"84b25b429f285c892420472383162a1e1b9b394583dec2f4add541b6d7ca7778\",\"compressed_sha256\":\"b9880aa7bd3d4746ad7ca496650fc584737bb8eaf54d7682914cd18fb61ca225\",\"compressed_bytes\":20744,\"payload_sha256\":\"f4056f786ffb7c6f954c28f3e362bf00822a02180dc4209cf35853b21a8b9a6d\",\"source_commit\":\"40918c95d41974944236d341ffa345b762ccaed6\",\"source_sha256\":\"eb9258c22dbfd08471335c0217db1cb4155acea9b54440ae7167929c8ca64469\",\"source_bytes\":53219,\"parts\":[{\"index\":0,\"characters\":6915,\"sha256\":\"e56ffbbdf91b3616e33b05a350d09e350ecc8d1f11adcd0b752fff2dc8575507\"},{\"index\":1,\"characters\":6915,\"sha256\":\"9c365cd13aa9b58263ef4d73c442a5906ddd927c19fd45df167581ba13564fd2\"},{\"index\":2,\"characters\":6915,\"sha256\":\"3700d3c43533ecd6a056db067b23abaf90202618b9ea7e91461261ee5eebfea4\"},{\"index\":3,\"characters\":6915,\"sha256\":\"e1851f95b9f187df7cb898dbcb1a55b0e1eb2ff7d29e20be5d21c2aaaead6213\"}]}")
pieces = []
for part in manifest["parts"]:
    data = (transfer / ("part-%02d.b64" % part["index"])).read_bytes()
    assert len(data) == part["characters"]
    assert hashlib.sha256(data).hexdigest() == part["sha256"]
    pieces.append(data)
encoded = b"".join(pieces)
assert hashlib.sha256(encoded).hexdigest() == manifest["base64_sha256"]
packed = base64.b64decode(encoded, validate=True)
assert hashlib.sha256(packed).hexdigest() == manifest["compressed_sha256"]
raw = gzip.decompress(packed)
assert hashlib.sha256(raw).hexdigest() == manifest["payload_sha256"]
payload = json.loads(raw)
entry = payload["entry"]
source = entry["source"].encode("utf-8")
assert len(source) == entry["bytes"]
assert hashlib.sha256(source).hexdigest() == entry["sha256"]
(transfer / "payload.json").write_bytes(raw)
bundle = transfer / entry["name"]
bundle.write_bytes(source)
command = ["node", str(bundle), str(transfer / "result.json"), "20000"]
native_stdout = open(transfer / "node.stdout.log", "wb")
native_stderr = open(transfer / "node.stderr.log", "wb")
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
native_process = subprocess.Popen(command, cwd=transfer,
                                  stdout=native_stdout, stderr=native_stderr)
process_receipt = {
    "command": command,
    "pid": native_process.pid,
    "started_at": started,
    "native_tool": "python.exec",
    "python_version": platform.python_version(),
    "node_version": subprocess.check_output(["node", "--version"], text=True).strip(),
    "source_commit": entry["commit"],
    "source_sha256": entry["sha256"],
    "source_bytes": len(source),
    "original_module_commit": entry["originalCommit"],
    "payload_sha256": manifest["payload_sha256"],
    "verified_transfer_parts": 4,
}
(transfer / "process.json").write_text(json.dumps(process_receipt, indent=2) + "\n")
print(json.dumps(process_receipt))
print("Poll native_process.poll() in this same native Python session. Execute collect.py after exit status zero.")
