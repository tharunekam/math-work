"""Preserve the original per-file stock verdict, command, exit, phase costs and source."""
import base64
import hashlib
import json
from pathlib import Path

tree = json.loads(Path("packet/clean-tree.json").read_bytes())
target = tree["target"]
path = target["path"]
stem = Path(path).stem
folder = Path("result")
raw = (folder / (stem + "-verdict.json")).read_bytes()
verdict = json.loads(raw)
exit_code = int((folder / (stem + "-checker.exit")).read_text())
command = (folder / (stem + "-command.txt")).read_text().strip()
version = (folder / "lean-version.txt").read_text().strip()
timing = json.loads((folder / (stem + "-timing.json")).read_bytes())
if (verdict["file"] != path or verdict["verdict"] not in {"accepted", "rejected", "fault"}
        or command != f"bash /repo/tools/check.sh {path} /out/verdict.json"
        or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version or timing["exit"] != exit_code):
    raise ValueError("original compiler, theorem, timing, or command differs")
if verdict["verdict"] == "accepted" and (exit_code != 0 or not verdict["ok"] or verdict["errors"]):
    raise ValueError("accepted receipt does not match the checker exit and lint")
receipt = {"base": tree["base"], "head": tree["head"], "tree": tree["tree"],
           "source_sha256": target["sha256"], "source_blob": target["blob"], "path": path,
           "verdict": verdict["verdict"], "exit": exit_code, "lean_version": version,
           "command": command, "timing": timing, "sha256": hashlib.sha256(raw).hexdigest(),
           "base64": base64.b64encode(raw).decode()}
print("W402_CLEAN_RESIDUAL_STOCK " + json.dumps(receipt), flush=True)
