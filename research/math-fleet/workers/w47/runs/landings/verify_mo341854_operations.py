"""Replay the two exact operations-planner transitions against their immutable Git blobs."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def blob(oid):
    obj = json.loads(subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/git/blobs/" + oid]))
    data = base64.b64decode(obj["content"])
    assert git_blob(data) == oid and obj["sha"] == oid
    return data

def main():
    archive = json.loads(Path(sys.argv[1]).read_bytes())
    with tempfile.TemporaryDirectory() as root:
        temp = Path(root)
        script = temp / "agent_claims.py"
        script.write_bytes(blob(archive["planner"]["blob"]))
        for row in archive["transitions"]:
            state, legacy, action = (temp / name for name in ("state.json", "legacy.json", "action.json"))
            state.write_bytes(blob(row["operations_blob"]))
            legacy.write_bytes(blob(row["legacy_blob"]))
            action.write_text(json.dumps(row["action"]))
            command = [sys.executable, "-I", str(script), "--state", str(state), "--action", str(action),
                       "--head", row["operations_head"], "--blob", row["operations_blob"],
                       "--legacy-state", str(legacy), "--legacy-head", row["legacy_head"],
                       "--legacy-blob", row["legacy_blob"]]
            result = json.loads(subprocess.check_output(command))
            assert result["changed"] and result["status"] == row["action"]["op"]
            content = result["content"].encode()
            assert result["new_blob"] == git_blob(content) == row["new_blob"]
            assert content == blob(row["new_blob"])
            print(json.dumps({"action": result["status"], "revision": result["revision"],
                              "new_blob": result["new_blob"], "committed_head": row["head"]}))
if __name__ == "__main__":
    main()
