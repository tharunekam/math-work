"""Run the original bounded checker with the exact immutable E4/H1 prime prefix-rank certificate."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import os
import sys

folder = Path(__file__).resolve().parents[3]
spec = spec_from_file_location("bounded", folder / "bounded" / "check.py")
bounded = module_from_spec(spec)
spec.loader.exec_module(bounded)
if (bounded.ENDPOINT, bounded.PART) != (4, 1):
    raise ValueError("The clipped prime-rank certificate is the fourth endpoint's first interval")
bounded.PROOF_FOLDER = "alternative/middle-slices/operand-prefix"
bounded.EXPECTED_BLOBS[os.environ["PROOF"]] = "5ab74f9d8c809d9d011773cbe907848e67005627"
action, directory = sys.argv[1:]
workspace = Path(directory).resolve()
if action == "precheck":
    bounded.save(workspace, "precheck")
else:
    {"stage": bounded.stage, "check": bounded.check, "save": bounded.save}[action](workspace)
