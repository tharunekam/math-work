"""Run the unchanged canonical sandbox on the exact word-count H1 candidate."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import hashlib
import json
import os
import sys

folder = Path(__file__).resolve().parent
worker = folder.parents[3]
spec = spec_from_file_location("bounded", worker / "bounded" / "check.py")
bounded = module_from_spec(spec)
spec.loader.exec_module(bounded)
if (bounded.ENDPOINT, bounded.PART) != (4, 1):
    raise ValueError("The word-count source proves the fourth endpoint's first interval")

manifest = json.loads((folder / "word-candidate" / "manifest.json").read_text())
source = (folder / "word-candidate" / manifest["candidate"]).read_bytes()
expected_blob = "cf7c4baf7eba968e0583dca06204b9c5a8bf2902"
blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
if (manifest["canonical_target"] != os.environ["PROOF"]
        or blob != expected_blob or blob != manifest["git_blob"]
        or len(source) != manifest["bytes"] or len(source) > 524288
        or hashlib.sha256(source).hexdigest() != manifest["source_sha256"]):
    raise ValueError("The pinned word-count candidate does not match its manifest")

bounded.PROOF_FOLDER = "alternative/middle-slices/packed-count/broadword/word-candidate"
bounded.EXPECTED_BLOBS[os.environ["PROOF"]] = expected_blob
action, directory = sys.argv[1:]
workspace = Path(directory).resolve()
if action == "precheck":
    bounded.save(workspace, "precheck")
else:
    {"stage": bounded.stage, "check": bounded.check, "save": bounded.save}[action](workspace)
