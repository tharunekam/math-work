"""Recheck how far each of the four signed-filtered NW triples can extend."""
import json
from pathlib import Path

from corner_pairs import Corner

folder = Path(__file__).resolve().parent
table = json.loads((folder / "signed-profile-results.json").read_text())
patterns = table["mod6_one"]
for depth in range(15, 25):
    for pattern in patterns:
        model = Corner(depth)
        holes = tuple(map(tuple, pattern["points"]))
        result = model.admits(holes)
        print(depth, holes, result, model.nodes)
