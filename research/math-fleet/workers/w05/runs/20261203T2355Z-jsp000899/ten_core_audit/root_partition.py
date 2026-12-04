"""Independent direct bisector partition of the frozen 228 real patterns."""
import hashlib
import itertools
import json
from pathlib import Path

root = Path(__file__).resolve().parents[2]
catalog_path = root / 'research/ten_complete_228/catalog.json'
catalog = json.loads(catalog_path.read_text())
assert len(catalog) == 228
certificates = []
remaining = []
for index, entry in enumerate(catalog):
    assert entry['row'] == index + 1
    word = entry['word']
    assert len(word) == 45 and all(c in '012345' for c in word)
    matrix = [[None] * 10 for _ in range(10)]
    for (i, j), color in zip(itertools.combinations(range(10), 2), word):
        matrix[i][j] = matrix[j][i] = int(color)
    witnesses = []
    for a, b in itertools.combinations(range(10), 2):
        apices = [p for p in range(10) if p not in (a, b) and matrix[p][a] == matrix[p][b]]
        if len(apices) >= 3:
            witnesses.append({'base': [a, b], 'apices': apices[:3]})
    if witnesses:
        certificates.append({'row_zero_based': index, 'word': word, 'witness': witnesses[0]})
    else:
        remaining.append(index)

gram = [15, 16, 18, 19, 21, 28, 31, 52, 55, 184]
circle = list(range(199, 210)) + [211]
pentagon = [221, 222, 223]
assert len(certificates) == 203
assert remaining == gram + circle + pentagon
result = {
    'scope': 'Exact combinatorial bisector partition only; geometric exclusions are separate dependencies.',
    'catalog_sha256': hashlib.sha256(catalog_path.read_bytes()).hexdigest(),
    'counts': {'bisector': 203, 'gram': 10, 'nine_circle': 12, 'pentagon': 3},
    'gram_rows_zero_based': gram,
    'circle_rows_zero_based': circle,
    'pentagon_rows_zero_based': pentagon,
    'certificates': certificates,
}
print(json.dumps(result, indent=2))
