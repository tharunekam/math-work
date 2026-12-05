from hashlib import sha1
from itertools import combinations
from pathlib import Path
import re
import sys

parent = Path(sys.argv[1]).read_bytes()
assert sha1(b"blob " + str(len(parent)).encode() + b"\0" + parent).hexdigest() == "fed3527ea7c3182327813dc1d80cbc78b6fcfbeb"
statement = parent.decode().split("def H2 : Prop :=", 1)[1].split("/-- Branch", 1)[0]
signs = [
    ((int(a), int(b), int(c)), color == "true")
    for a, b, c, color in re.findall(r"g (\d+) (\d+) (\d+) = (true|false)", statement)
]
assert signs == [
    ((6, 7, 8), True), ((7, 8, 9), False), ((6, 7, 9), False),
    ((6, 8, 9), False), ((4, 5, 6), True), ((8, 10, 11), True),
    ((11, 12, 13), False),
]
assert "packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →" in statement
assert statement.rstrip().endswith("joined 4 4 ∨ joined 5 3")
triples = list(combinations(range(16), 3))
assert len(triples) == 560
print("Fixed signed variables in lexicographic, one-based order")
print([((1 if color else -1) * (triples.index(triple) + 1)) for triple, color in signs])
