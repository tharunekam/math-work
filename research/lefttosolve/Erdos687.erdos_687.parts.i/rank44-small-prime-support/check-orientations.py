from itertools import permutations
from pathlib import Path
import json

data = json.loads(Path(__file__).with_name("four-large-prime-family.json").read_text())
large = data["example_extra"]
profiles = set()
for reflected in (False, True):
    def position(x):
        return 308 - x if reflected else x

    small = [(p, position(r) % p) for p, r in data["half_rows"]]
    holes = [position(x) for x in data["half_remaining"]]
    for order in permutations(large):
        assignment = tuple(sorted(small + [(q, x % q) for q, x in zip(order, holes)]))
        survivors = [x for x in range(309) if all(x % p != r for p, r in assignment)]
        assert survivors == [0, 308]
        profiles.add(assignment)
assert len(profiles) == 48
print("All 48 distinct normalized gap starts have exactly the prescribed endpoints.")
