"""Expand W50's upper Gram records and packed embeddings to kernel-decidable propositions."""
from collections import Counter
from pathlib import Path
import json
import sys

gram_path, inclusion_path, output = map(Path, sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)
raw = gram_path.read_text(encoding="utf8").splitlines()
markers = json.loads(next(line[9:] for line in raw if line.startswith("# packed=")))
grams = [line for line in raw if line and not line.startswith("#")]
assert len(grams) == 510 and len(markers) == 50

def certificate(record):
    word, scale, divisors, expansion = record.split(":")
    m = {10: 5, 15: 6}[len(word)]
    k = 1 + max(map(int, word))
    code = sum(int(c) << (3 * i) for i, c in enumerate(word))
    factors = [divmod(int(t, 36), 8) for t in divisors.split(".")]
    terms = []
    for summand in expansion.split(","):
        marker, coefficient, *weight = summand.split("/")
        monomial = int(weight[0], 36) if weight else 1
        terms.append(f"({markers[int(marker,36)]},[({monomial},{int(coefficient,36)})])")
    fs = ",".join(f"({x},{y})" for x, y in factors)
    body = f"({{word := {code}, scale := {int(scale,36)}, factors := [{fs}], terms := [{','.join(terms)}]}} : Certificate)"
    return m, k, body

groups = [[] for _ in grams]
identifiers = set()
for row in inclusion_path.read_text(encoding="utf8").splitlines():
    if not row or row.startswith("#"):
        continue
    label, n, outer, index, sites, colors = row.split()
    assert label not in identifiers
    identifiers.add(label)
    n, index = int(n), int(index)
    assert n in (8, 9) and 0 <= index < 477
    groups[index].append((n, int(outer, 36), int(sites, 36), int(colors, 36)))
assert len(identifiers) == 7881 and all(groups[:477]) and not any(groups[477:])
certificates = [certificate(row) for row in grams]
assert Counter(k for m, k, body in certificates[:477]) == {3:7, 4:76, 5:394}

page_count = 48
pages = [[] for _ in range(page_count)]
weights = [0] * page_count
for idx in sorted(range(len(grams)), key=lambda i: -(14 + len(groups[i]))):
    dest = min(range(page_count), key=weights.__getitem__)
    pages[dest].append(idx)
    weights[dest] += 14 + len(groups[idx])

def write(name, body):
    (output / (name + ".lean")).write_text(body, encoding="utf8", newline="\n")

header = "\n\nnamespace Erdos132.AnchorObstructions\nopen Erdos132.ReflectedPattern (Certificate)\n"
for page, partition in enumerate(pages):
    records = []
    for idx in sorted(partition):
        m, k, cert = certificates[idx]
        extensions = [f"⟨{n},{o},{s},{c}⟩" for n, o, s, c in groups[idx]]
        records.append(f"⟨{m},{k},{cert},[{','.join(extensions)}]⟩")
    name = f"AnchorObstructionPage{page:03}"
    source = "import AnchorObstructions" + header
    source += f"\ndef upper{page:03} : List Obstruction := [\n  " + ",\n  ".join(records) + "]\n"
    source += f"\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem valid{page:03} : upper{page:03}.all Obstruction.valid=true := by decide\n"
    source += f"\nend Erdos132.AnchorObstructions\n#print axioms Erdos132.AnchorObstructions.valid{page:03}\n"
    write(name, source)

def balanced(xs):
    if len(xs) == 1:
        return xs[0]
    mid = len(xs) // 2
    return f"({balanced(xs[:mid])} ++ {balanced(xs[mid:])})"

ids = range(page_count)
combined = "\n".join(f"import AnchorObstructionPage{i:03}" for i in ids) + header
combined += "\ndef upperBank : List Obstruction := " + balanced([f"upper{i:03}" for i in ids]) + "\n"
combined += "\nset_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in\ntheorem upper_valid : upperBank.all Obstruction.valid=true := by\n"
combined += "  simp [upperBank,List.all_append," + ",".join(f"valid{i:03}" for i in ids) + "]\n"
combined += "\nend Erdos132.AnchorObstructions\n#print axioms Erdos132.AnchorObstructions.upper_valid\n"
write("AnchorObstructionAll", combined)
print(json.dumps({"records":len(grams),"embeddings":len(identifiers),"pages":page_count,"max_weight":max(weights)}))
