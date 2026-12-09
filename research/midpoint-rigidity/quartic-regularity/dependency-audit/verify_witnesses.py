"""Verify the explicit-name dependency witness for the accepted W100 midpoint proof.

python verify_witnesses.py F10.lean native-exact-reachable.jsonl.gz strict-witnesses.jsonl.gz
"""
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

source, graph, witnesses = map(Path, sys.argv[1:])
raw = source.read_bytes()
graph_data = gzip.decompress(graph.read_bytes())
assert hashlib.sha256(raw).hexdigest() == '7bbd09343fc7fb6f4d70a9b2549b7024c7271bff10a2ed48829f63934b2f3fa9'
assert hashlib.sha256(graph_data).hexdigest() == '5b5f3e5e53f0bd55bedb33c5e6c5aaf7080a16990309da8f88071a39ef082e0a'
lines = raw.decode().splitlines(keepends=True)
decl = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|public|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+([\w.'!?]+)")
scope, names, spans = [], {}, {}
for i, line in enumerate(lines):
    if not line.strip() or line[0].isspace():
        continue
    line = line.strip()
    if line.startswith('namespace '):
        scope.append(line.split()[1])
    elif line.startswith(('section', 'noncomputable section')):
        scope.append('')
    elif line == 'end' or line.startswith('end '):
        scope.pop()
    elif m := decl.match(line):
        name = '.'.join([s for s in scope if s] + [m[1]])
        assert name not in names
        names[name] = i+1
        end = i+1
        while end < len(lines) and (not lines[end].strip() or lines[end][0].isspace() or lines[end].startswith(('|','}'))):
            end += 1
        while end > i+1 and not lines[end-1].strip():
            end -= 1
        spans[name] = end
assert not scope and len(names) == 2081
stems = Counter(name.rsplit('.', 1)[-1] for name in names)
def map_native(name):
    if name == 'MidpointCatalogBridge.exact_rigidity':
        return 'OMA.solution'
    return re.sub(r'^_private\..*?\.\d+\.', '', name)
edges, modules = defaultdict(set), defaultdict(set)
for row in map(json.loads, graph_data.splitlines()):
    parent = map_native(row['name'])
    if parent in names:
        modules[parent].add(row['module'])
        edges[parent].update(map(map_native, row['dependencies']))

touched, visited = set(), set()
byte_total = 0
for row in map(json.loads, gzip.decompress(witnesses.read_bytes()).splitlines()):
    name, p = row['name'], row['citing_name']
    start, end = names[name], spans[name]
    assert name not in visited and (start,end) == (row['start'],row['end'])
    assert row['module'] in modules[name]
    body = ''.join(lines[start-1:end])
    assert row['bytes'] == len(body.encode())
    for ln in range(start,end+1):
        assert ln not in touched
        touched.add(ln)
    byte_total += row['bytes']
    if p is None:
        assert not visited and name == 'OMA.solution'
    else:
        assert p in visited and name in edges[p] and names[name] < names[p]
        stem = name.rsplit('.',1)[-1]
        assert len(stem) >= 8 and stems[stem] == 1
        safe = '\n'.join(l.split('--',1)[0] for l in lines[names[p]-1:spans[p]]
                         if not re.search(r'\b(first|try|library_search|exact\?|apply\?|first_success|firstResult|run_tac)\b',l))
        assert re.search(r"(?<![\w'])"+re.escape(stem)+r"(?![\w'])", safe)
        assert not re.search(r'\b(?:have|let|intro|rename_i)\s+'+re.escape(stem)+r'\b|[({⦃]\s*'+re.escape(stem)+r'\b',safe)
    visited.add(name)
assert len(visited) == 878 and byte_total == 641672
print(f'{len(visited)} declarations, {len(visited)-1} native edges corroborated in F10 source, {byte_total} disjoint UTF-8 bytes.')
