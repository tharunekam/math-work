"""Evaluate the actual packed Lean lookup expressions and audit their inequalities."""
from hashlib import sha256
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
source = next((root / "h4" / "proofs").glob("*.lean"))
raw = source.read_bytes()
text = raw.decode()
tables = {}


def parse(body):
    tokens = re.findall(r'[A-Za-z][A-Za-z0-9]*|[0-9]+|[()<=]', body)
    pos = 0

    def take(token):
        nonlocal pos
        assert tokens[pos] == token, (pos, token, tokens[pos])
        pos += 1

    def expr():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            node = expr()
            take(")")
            return node
        if tok == "if":
            take("i")
            op, val = tokens[pos:pos + 2]
            pos += 2
            assert op in ("=", "<")
            take("then")
            left = expr()
            take("else")
            return (op, int(val), left, expr())
        if tok.isdigit():
            return int(tok)
        take("i")
        return tok

    tree = expr()
    assert pos == len(tokens)
    return tree


def table(name, i):
    node = tables[name]
    while not isinstance(node, int):
        if isinstance(node, str):
            node = tables[node]
        else:
            op, value, yes, no = node
            node = yes if (i == value if op == "=" else i < value) else no
    return node


for match in re.finditer(r'^(?:private )?def (\w+Table(?:P\d+)?) \((?:_?i|_) : Nat\) : Nat :=\s+([^\n]+)',text,re.M):
    tables[match[1]] = parse(match[2])


def decode(name, index, width, offset):
    packed = table(name + "Table", index // 8)
    return ((packed >> (width * (index % 8))) % (1 << width)) - offset


w = [decode("weight", i, 18, 0) for i in range(329)]
phase = [decode("phase", i, 18, 131072) for i in range(657)]
bias = [decode("bias", i, 21, 1048576) for i in range(657)]
charge = [decode("charge", i, 21, 0) for i in range(328)]
feature = [[((table("featureTable",i) >> (16*j)) % 65536) - 32768
            for j in range(16)] for i in range(329)]
external = json.loads((root / "h4" / "integer-gram.json").read_text())
assert (feature, w, phase) == (external["features"], external["difference"], external["sum"])
lowest = None
for a in range(329):
    for b in range(329):
        dot = sum(x*y for x,y in zip(feature[a], feature[b]))
        residual = 10000*(w[abs(a-b)] - 101900 - phase[a+b] + 8) - dot
        assert residual >= 0
        entry = (residual, a, b)
        if lowest is None or entry < lowest:
            lowest = entry
for h in range(1,329):
    assert charge[h-1] == max(w[h]*d - 10000*d*d for d in range(64))
comparisons = 0
for s in range(657):
    candidates = set(range(8))
    if s <= 328:
        candidates.discard(0)
    candidates &= set(range(min(s+1,657-s)+1))
    if s%2:
        candidates &= {0,2,4,6}
    if s in (0,1):
        candidates &= {s+1}
    if s == 2:
        candidates &= {1,3,5,7}
    comparisons += len(candidates)
    assert bias[s] == min(10000*(6*r+7*(r%2)-r*r)+(phase[s]-28770)*r
                          +37740*(r%2) for r in candidates)
a = 10000 + 101900 - 8 + 28770 - 60000
b = -w[0] - 37740 - 70000
c = sum(bias)-2*sum(charge)
margin = a*54*54 + b*54 + c
first_step = a*109+b
assert (a,b,c,margin) == (80662,-320590,-217082643,815889)
assert first_step > 0
out = {"lean_file_sha256":sha256(raw).hexdigest(),"lookup_functions":len(tables),"ordered_gram_pairs":329**2,
       "least_gram_slack_and_pair":lowest,"charge_cases":328*64,"admissible_bias_cases":comparisons,
       "sum_bias":sum(bias),"sum_charge":sum(charge),"weight_zero":w[0],
       "quadratic_coefficients":[a,b,c],"minimum_at_54":margin,"increase_54_to_55":first_step}
print(json.dumps(out,indent=2))
