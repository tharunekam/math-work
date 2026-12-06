"""Run the original bounded checker with the exact immutable E4/H2 plane certificate."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import os
import sys

folder = Path(__file__).resolve().parents[3]
spec = spec_from_file_location("bounded", folder / "bounded" / "check.py")
bounded = module_from_spec(spec)
spec.loader.exec_module(bounded)
if (bounded.ENDPOINT, bounded.PART) != (4, 2):
    raise ValueError("The plane certificate is the fourth endpoint's second interval")
bounded.PROOF_FOLDER = "alternative/middle-slices/fixed-planes"
bounded.EXPECTED_BLOBS[os.environ["PROOF"]] = "cc47fd4b2e20ea8e282bfa6b7d30f08586543027"
action, directory = sys.argv[1:]
workspace = Path(directory).resolve()
if action == "precheck":
    bounded.save(workspace, "precheck")
else:
    {"stage": bounded.stage, "check": bounded.check, "save": bounded.save}[action](workspace)
