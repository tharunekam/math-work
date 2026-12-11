"""Build four exact outstanding packed tests from the authenticated original source."""
from pathlib import Path
import argparse
import hashlib
import json
import re

SESSION = 'sess-20261211-2240-ced9'
TARGET = 'Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3'
CHOSEN = [('ordinary', 12329), ('ordinary', 13649), ('sixHoles', 16361), ('sixHoles', 21269)]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--input-dir', type=Path, required=True)
p.add_argument('--output-dir', type=Path, required=True)
a = p.parse_args()
data = (a.input_dir / 'PureNumericDefault.lean').read_bytes()
receipt = json.loads((a.input_dir / 'original-receipt.json').read_text())
digest = lambda b: hashlib.sha256(b).hexdigest()
assert digest(data) == receipt['sources']['PureNumericDefault.lean']['sha256']
text = data.decode()

def array(name):
    m = re.search(r'^def ' + re.escape(name) + r'[^:=]*:?[^:=]*:=\s*\[([^]]*)\]', text, re.M | re.S)
    assert m is not None, name
    return [int(x, 0) for x in re.findall(r'0x[0-9a-fA-F]+|\d+', m[1])]

all_rows = {}
for mode, prefix, chunks, rowname, count in [
    ('ordinary', 'ordinary', 22, 'ordinaryRows', 849),
    ('sixHoles', 'sixHoles', 2, 'sixHoleRows', 73),
]:
    bases = array(rowname)
    cells = sum((array(prefix + str(i)) for i in range(chunks)), [])
    assert len(bases) == len(cells) == count
    assert len(set(bases)) == count
    for index, (base, cell) in enumerate(zip(bases, cells)):
        all_rows[(mode, base)] = (index, cell)

a.output_dir.mkdir(parents=True, exist_ok=True)
(a.output_dir / 'PureNumericDefault.lean').write_bytes(data)
modules = [{'module': 'PureNumericDefault', 'path': 'PureNumericDefault.lean', 'sha256': digest(data),
            'imports': re.findall(r'^import ([A-Za-z0-9_.]+)$', text, re.M)}]
rows = []
for mode, base in CHOSEN:
    index, cell = all_rows[(mode, base)]
    name = ('Ordinary' if mode == 'ordinary' else 'SixHoles') + str(base)
    module = 'Cell' + name
    namespace = 'E1052H3Ced9.' + name
    rowlist = 'ordinaryRows' if mode == 'ordinary' else 'sixHoleRows'
    celllist = 'ordinaryCells' if mode == 'ordinary' else 'sixHolesCells'
    src = f'''import PureNumericDefault

/-! Exact inherited H3 row; certificate and original table positions are unchanged. -/
namespace {namespace}
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : {rowlist}[{index}]? = some {base} ∧
    {celllist}[{index}]? = some {hex(cell)} := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .{mode} {base} {hex(cell)} = true := by decide +kernel

theorem closed : (searchMode {base} 53 .{mode}).unresolved = 0 :=
  single _ _ _ accepted

end {namespace}
'''.encode()
    (a.output_dir / (module + '.lean')).write_bytes(src)
    modules.append({'module': module, 'path': module + '.lean', 'sha256': digest(src), 'imports': ['PureNumericDefault']})
    rows.append({'id': f'{mode}-{index}-{base}', 'mode': mode, 'base': base, 'original_index': index,
                 'certificate': hex(cell), 'module': module, 'theorem': namespace + '.accepted',
                 'semantic_theorem': namespace + '.closed', 'position_theorem': namespace + '.position'})
manifest = {'schema_version': 1, 'session_id': SESSION, 'target': TARGET,
            'scope': 'Four outstanding exact packed tests only. Full H3 remains open.',
            'original_source_sha256': digest(data),
            'original_receipt_git_path': 'verification/erdos1052/session-e6b4/h3/split-48455811204/two-cells/receipt.json',
            'original_rows': {'ordinary': 849, 'sixHoles': 73},
            'modules': modules, 'rows': rows}
out = (json.dumps(manifest, indent=2) + '\n').encode()
(a.output_dir / 'manifest.json').write_bytes(out)
print(json.dumps({'manifest_sha256': digest(out), 'rows': [r['id'] for r in rows]}))
