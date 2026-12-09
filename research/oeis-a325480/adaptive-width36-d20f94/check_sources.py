"""Check every original seed-25 module, its exact interval, and the final 71-offset coverage."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from tarfile import open as tar_open

ARCHIVE = '46f91d1fcd6c10d2225a4b6610907911ada68b4c93d75b55aa0534d511fd9922'
WORKER = '09832ac96c2a434832747c8c992aa26eee8cfcbe'


def summarize(source, manifest, archive):
    j = json.loads(manifest.read_bytes())
    assert j['seed'] == 25 and j['nodes'] == 7784 and len(j['groups']) == 23
    assert j['archive_sha256'] == ARCHIVE == sha256(archive.read_bytes()).hexdigest()
    assert len(j['modules']) == 47
    with tar_open(archive, 'r:gz') as tar:
        archived = {Path(z.name).stem: tar.extractfile(z).read() for z in tar if z.isfile()}
    assert set(archived) == set(j['modules'])
    rows = []
    position = 0
    for group in j['groups']:
        lo, hi = group['lo'], group['hi']
        assert lo == position < hi <= 71
        result = (source / (group['result'] + '.lean')).read_text()
        matches = [(int(a), int(b)) for a, b in re.findall(r'private theorem adaptive_25_\d+ : Covered 25 (\d+) (\d+) :=', result)]
        assert matches == [(k, k + 1) for k in range(lo, hi)]
        assert f'theorem adaptive_25_span_{lo}_{hi} : Covered 25 {lo} {hi}' in result
        rows.append({'range': [lo, hi], 'nodes': group['nodes'], 'data': group['data'], 'result': group['result']})
        position = hi
    assert position == 71 and sum(g['nodes'] for g in rows) == j['nodes']
    for name, expected in j['modules'].items():
        data = (source / (name + '.lean')).read_bytes()
        assert data == archived[name] and sha256(data).hexdigest() == expected, name
        assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b', data), name
    final = archived['Owner36AdaptiveSeed25'].decode()
    assert 'theorem checkedAdaptiveSeed25 : checkOwnerSeed 36 25 = true' in final
    return {'worker': WORKER, 'archive_sha256': ARCHIVE, 'seed': 25, 'offsets': 71,
            'nodes': 7784, 'modules': 47, 'groups': rows, 'source_sha256': j['modules']}


if __name__ == '__main__':
    base = Path(sys.argv[1])
    print(json.dumps(summarize(base/'sources', base/'adaptive-seed-25.json', base/'adaptive-seed-25.tar.gz'), indent=2))
