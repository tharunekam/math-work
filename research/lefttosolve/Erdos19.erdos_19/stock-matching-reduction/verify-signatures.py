from pathlib import Path
import json
import sys

verdict, expected = (json.loads(Path(f).read_bytes()) for f in sys.argv[1:])
assert verdict["ok"] and verdict["type"] == "reduction" and verdict["target"] == expected["target"]
assert verdict["hypotheses"] == [child["body"] for child in expected["children"]]
print("Both prospective child statements exactly match the official parser.")
