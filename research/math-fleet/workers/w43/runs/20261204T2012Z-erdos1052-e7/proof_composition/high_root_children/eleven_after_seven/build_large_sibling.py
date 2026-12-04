"""Partition the 3,422-node prime-17 branch and generate ordinary Strong checks."""
import base64
import gzip
import hashlib
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
dest = root/'prime17'
dest.mkdir(exist_ok=True)
source_dir = dest/'data'
source_dir.mkdir(exist_ok=True)
archive = root/'closed_traces.jsonl.gz.b64'
state = json.loads((root/'child_17/checkpoint.json').read_text())
segments = {s['file']: s for s in state['sealed_chunks']}
rows = {}
for line in gzip.decompress(base64.b64decode(archive.read_bytes())).splitlines():
    record = json.loads(line)
    if record['prime'] == 17:
        data = record['content'].encode()
        assert hashlib.sha256(data).hexdigest() == segments[record['file']]['sha256']
        for row in map(json.loads,data.splitlines()):
            assert row['id'] not in rows
            rows[row['id']] = row
assert len(rows) == state['closed_nodes'] == 3422 and not state['frames']
states = {}
def assign(node_id, values):
    states[node_id] = values
    for prime, child_id in rows[node_id]['children']:
        assign(child_id, [prime]+values)
assign(0,state['initial_X'])
assert len(states) == len(rows)
# Complete the children first. Attach small connected portions of their
# top chunks while space remains; the rest become explicit checked holes.
budget = int(sys.argv[1]) if len(sys.argv)>1 else 24
groups = {}
def group(node_id):
    children = [(child_id,group(child_id)) for _,child_id in rows[node_id]['children']]
    included = {node_id}
    for child_id, portion in sorted(children,key=lambda item:len(item[1])):
        if len(portion)+len(included) <= budget:
            included.update(portion)
        else:
            groups[child_id] = portion
    return included
groups[0] = group(0)
assert sorted(i for portion in groups.values() for i in portion)==list(range(3422))
plan = []
def name(i): return 'ElevenP17C'+str(i)
for head, portion in sorted(groups.items(),reverse=True):
    cuts = []
    declarations = []
    cache = {}
    def emit(node_id):
        if node_id not in portion:
            assert node_id in groups and node_id > head
            cuts.append(node_id)
            return '.cut'
        row = rows[node_id]
        children = tuple((prime,emit(child)) for prime,child in row['children'])
        key = (row['U'],row['V'],children)
        if key not in cache:
            label = 'node'+str(len(cache))
            branch_text = '['+', '.join(f'({p},{v})' for p,v in children)+']'
            declarations.append(f'def {label} : SharpCert := .node {row["U"]} {row["V"]} {branch_text}')
            cache[key]=label
        return cache[key]
    tree = emit(head)
    holes = '['+', '.join(f'({states[i]},{rows[i]["N"]})' for i in cuts)+']'
    namespace = 'SevenHigh.ElevenLargeSibling.'+name(head)
    theorem = f'theorem checked : SevenHighStrong.sharpCheck {holes} 64 {states[head]} {rows[head]["N"]} {tree} = true := by decide +kernel'
    body = '\n'.join(declarations)+'\n\n'+theorem+'\n'
    content = 'import SevenHighStrongData\n\nset_option autoImplicit false\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n\nnamespace '+namespace+'\nopen SevenHigh\n\n'+body+'\nend '+namespace+'\n#print axioms '+namespace+'.checked\n'
    path = source_dir/(name(head)+'.lean')
    path.write_text(content)
    plan.append({'module':name(head),'head':head,'state':states[head],'N':rows[head]['N'],'nodes':len(portion),'cuts':cuts,'tree':tree,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
(dest/'plan.json').write_text(json.dumps({'budget':budget,'total':3422,'trace_archive_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),'chunks':plan},separators=(',',':'))+'\n')
print(len(plan),'chunks',sum(len(p['cuts']) for p in plan),'opaque joins',max(len(p['cuts']) for p in plan),'max cuts',sum(p.stat().st_size for p in source_dir.glob('*.lean')),'source bytes')
