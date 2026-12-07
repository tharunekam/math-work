import importlib.util
import json
import sys
from pathlib import Path

source = Path(sys.argv[1]).resolve()
spec = importlib.util.spec_from_file_location("secants", source)
secants = importlib.util.module_from_spec(spec)
spec.loader.exec_module(secants)
new_point = (-519610, -359882, 571748, 1)
assert secants.equation(new_point, 210768) == 0
pool = secants.seed_data() | {secants.orbit(new_point)}
record = {"new_point": new_point, "initial_orbits": len(pool),
          "positive_control": secants.control(), "rounds": []}
for width in (len(pool), 384, 1100):
    generated, result = secants.generate(pool, width)
    record["rounds"].append(result)
    print(json.dumps(record, sort_keys=True), flush=True)
    if result["all_odd"]:
        break
    pool.update(generated)
