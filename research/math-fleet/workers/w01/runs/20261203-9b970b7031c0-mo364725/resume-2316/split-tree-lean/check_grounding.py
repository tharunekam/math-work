"""Compare the actual matrix literal and the sixteen Lean witnesses to the frozen source."""
import ast
import hashlib
import json
import re
from pathlib import Path

here = Path(__file__).resolve().parent
reference = here / 'input-receipt.json'
assert hashlib.sha256(reference.read_bytes()).hexdigest() == '3eff60d515dcea2e93c47f845a449d88e9533d37edb6b6a80c3cf1e6ca70698d'
data = json.loads(reference.read_text())
lean = (here / 'SplitTree.lean').read_text()
rows = [[cell.strip() for cell in row.split(',')] for row in re.search(r'!!\[(.*?)\]', lean, re.S)[1].split(';')]
assert len(rows) == 4 and all(len(row) == 8 for row in rows)
cases = re.findall(r'exact ⟨(\d), (\d), (\d), (\d), by decide, by decide, by decide, Or\.(inl|inr)', lean)
assert len(cases) == 16

def evaluate(node, bits):
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return node.value
    if isinstance(node, ast.Name):
        return bits[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -evaluate(node.operand, bits)
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
        return evaluate(node.left, bits) - evaluate(node.right, bits)
    raise ValueError(ast.dump(node))

for row, case in zip(data['witnesses'], cases, strict=True):
    bits = dict(zip(('y', 'w', 'hp', 'hm'), row['bits'], strict=True))
    matrix = [[evaluate(ast.parse(cell, mode='eval').body, bits) for cell in line] for line in rows]
    assert [list(column) for column in zip(*matrix)] == row['matrix_columns']
    assert list(map(int, case[:4])) == row['witness']['columns']
    assert (1 if case[4] == 'inl' else -1) == row['witness']['determinant']
print('16 assignments; all 512 literal entries and 16 ordered, signed witnesses match the independent receipt.')
