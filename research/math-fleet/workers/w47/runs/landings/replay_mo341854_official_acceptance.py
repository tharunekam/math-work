"""Replay all three legacy observation transitions with the original coordination module."""
import argparse
import importlib.util
import json
from pathlib import Path

parser = argparse.ArgumentParser()
for name in ("coordination", "before", "receipt", "expected"):
    parser.add_argument(name, type=Path)
args = parser.parse_args()
spec = importlib.util.spec_from_file_location("coordination", args.coordination)
coordination = importlib.util.module_from_spec(spec)
spec.loader.exec_module(coordination)
state = json.loads(args.before.read_text())
receipt = json.loads(args.receipt.read_text())
for action in receipt["actions"]:
    state, outcome = coordination.transition(state, action)
    assert outcome["changed"]
expected = args.expected.read_bytes()
assert coordination.content(state).encode() == expected
assert state["targets"]["mo-341854"]["record"]["stage"] == "accepted"
print("All observer transitions exactly match the published CONTROL.json bytes.")
