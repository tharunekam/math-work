"""Restore immutable Lean files, then distribute them without omissions or duplicates."""
from pathlib import Path
import base64, hashlib, io, json, os, re, sys, tarfile

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def restore(src, checker, region, expected):
    m = json.loads((src/'manifest.json').read_bytes())
    assert m['region'] == region and m['sha256'] == expected
    chunks = []
    for i, part in enumerate(m['parts']):
        assert part['path'] == f'sources-{i:02d}.xz.b64'
        data = base64.b64decode((src/part['path']).read_bytes().strip(), validate=True)
        assert len(data) == part['bytes'] and digest(data) == part['sha256']
        chunks.append(data)
    raw = b''.join(chunks)
    assert digest(raw) == expected
    root = 'Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H1.R1'
    with tarfile.open(fileobj=io.BytesIO(raw), mode='r:xz') as archive:
        assert archive.getnames() == m['paths'] and len(set(m['paths'])) == len(m['paths'])
        for name in m['paths']:
            path = Path(name)
            assert len(path.parts) == 2 and path.parts[0] in ('proofs', 'reductions')
            assert re.fullmatch(re.escape(root) + r'(?:\.(?:R1|H[1-4]))*\.lean', path.name)
            member = archive.getmember(name)
            assert member.isfile() and 0 < member.size <= 524288
            source = archive.extractfile(member).read()
            assert digest(source) == m['files'][name]
            dst = checker/path
            dst.parent.mkdir(exist_ok=True, parents=True)
            dst.write_bytes(source)
    return m

def partition(records, count):
    lanes = [[] for _ in range(count)]
    totals = [0]*count
    for rec in sorted(records, key=lambda r: (-r['source_bytes'], r['file'])):
        i = min(range(count), key=lambda j: (totals[j], j))
        lanes[i].append(rec['file'])
        totals[i] += rec['source_bytes'] + 20000
    for lane in lanes:
        lane.sort(key=lambda s: (s.count('.'), s))
    full = [p for lane in lanes for p in lane]
    assert len(set(full)) == len(full) == len(records)
    assert set(full) == {r['file'] for r in records}
    return lanes

if __name__ == '__main__':
    region, part, count = map(int, sys.argv[1:])
    ws = Path(os.environ['GITHUB_WORKSPACE'])
    base = ws/'evidence'/os.environ['EVIDENCE_PATH']/'physical'
    cfg = json.loads((base/'official-request.json').read_bytes())['regions'][str(region)]
    assert count == cfg['lanes'] and 0 <= part < count
    m = restore(base/f'C{region:02}', ws/'checker', region, cfg['archive_sha256'])
    lanes = partition(m['physical_cases'], count)
    assert len(m['physical_cases']) == cfg['cases']
    out = ws/'results'
    out.mkdir(exist_ok=True)
    (out/'targets.txt').write_text('\n'.join(lanes[part])+'\n')
    (out/'manifest.json').write_text(json.dumps({s:m['files'][s] for s in lanes[part]},sort_keys=True)+'\n')
    (out/'allocation.json').write_text(json.dumps({'region': region, 'lane': part, 'lanes': count,
        'archive_sha256': cfg['archive_sha256'], 'verified_target_count': cfg['cases']},indent=2)+'\n')
