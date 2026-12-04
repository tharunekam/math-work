"""Check all six Lean determinant formulas on the independent tetrahedron data."""
import ast
import hashlib
import itertools
import json
import re
from pathlib import Path

here = Path(__file__).resolve().parent
source = (here / 'RainbowCore.lean').read_text()
reference = here / 'input-receipt.json'
assert hashlib.sha256(reference.read_bytes()).hexdigest() == 'bb1d997c5eb88e2f626a64e0c79156f39e83f46ad17da97082313dada0d857c3'
data = json.loads(reference.read_text())
literal = re.search(r'!!\[(.*?)\]', source, re.S)[1]
rows = [[int(x) for x in line.split(',')] for line in literal.split(';')]
assert list(map(list, zip(*rows))) == data['types']
assert data['forced_tetra_patterns'] == [[2,7,8],[1,6,9]]
assert data['cases_per_pattern'] == [288,288]
assert 'Matrix.of ![types 0, types 1, types 2, δ]' in source

def evaluate(node, delta):
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return node.value
    if isinstance(node, ast.Name) and re.fullmatch(r'x[0-9]', node.id):
        return delta[int(node.id[1:])]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -evaluate(node.operand, delta)
    if isinstance(node, ast.BinOp):
        a, b = evaluate(node.left, delta), evaluate(node.right, delta)
        if isinstance(node.op, ast.Add):
            return a+b
        if isinstance(node.op, ast.Sub):
            return a-b
        if isinstance(node.op, ast.Mult):
            return a*b
    raise ValueError(ast.dump(node))

forms = []
for cols, form in re.findall(r'minor δ ([\d ]+?) = (.*?) := by', source):
    ids = tuple(map(int, cols.split()))
    formula = re.sub(r'δ (\d+)',r'x\1',form)
    forms.append((ids,ast.parse(formula,mode='eval').body))
assert len(forms) == 6
perms = [(p,(-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i+1,4))) for p in itertools.permutations(range(4))]
for rec in data['witnesses']:
    d = rec['delta']; matrix = rows+[d]
    values = []
    for ids, formula in forms:
        v = sum(s*matrix[0][ids[p[0]]]*matrix[1][ids[p[1]]]*matrix[2][ids[p[2]]]*matrix[3][ids[p[3]]] for p,s in perms)
        assert v == evaluate(formula,d)
        values.append(v)
    assert any(abs(v)==1 for v in values)
print('Literal chart agrees with the independent input. All six determinant identities and coverage passed on all 288+288 listed pattern assignments.')
