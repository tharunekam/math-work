"""Print the physical mixed-radix embedding codes of the exact candidate, keyed by event."""
import importlib.util
import json
from pathlib import Path
import sys

area = Path(__file__).resolve().parents[1]
reader_source = area / "window-reader/check_fields.py"
spec = importlib.util.spec_from_file_location("packet_reader", reader_source)
reader = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reader)

tables = reader.parse(Path(sys.argv[1]).read_text())
profiles = json.loads((area / "verification/independent-graph-replay.json").read_bytes())
result = {}
for item in profiles:
    order = item["order"]
    pages, trees = tables[order]
    stream = reader.Stream(pages, True)
    copies = {}
    for event in range(item["nodes"]):
        instruction = stream.step(trees)
        if instruction[0] == "copy":
            copies[str(event)] = str(instruction[2])
    assert len(copies) == item["copies"]
    result[str(order)] = copies
print(json.dumps(result, separators=(",", ":")))
