"""Certify consecutive ranges of the two dense-half catalogues using physical integer inequalities."""
import argparse
from contextlib import ExitStack
import gzip
import hashlib
import json
import mmap
import os
from pathlib import Path
import struct
import subprocess
import time
from verify import all_rows, verify_tree

CATALOGUES = {
    21: (8281508, 'f0b861b586df0e271086aed0f92bb4b5bd34e02949e756e36405c21ae0223087'),
    22: (265779, 'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0'),
}

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def run(words, solver, dest, k, lane, lanes):
    size, identity = CATALOGUES[k]
    assert 0 <= lane < lanes <= size
    assert words.stat().st_size == 8*size and digest(words) == identity
    begin, end = size*lane//lanes, size*(lane+1)//lanes
    dest.mkdir(parents=True, exist_ok=True)
    label = f'{k}-{lane:02}'
    archive = dest / f'physical-{label}.jsonl.gz'
    summary = dest / f'summary-{label}.json'
    text = dest / f'words-{label}.txt'
    with words.open('rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as view:
        expected = [w[0] for w in struct.iter_unpack('<Q', view[8*begin:8*end])]
    assert len(expected) == end-begin and all(a<b for a,b in zip(expected, expected[1:]))
    with text.open('w') as listing:
        listing.writelines(str(w)+'\n' for w in expected)
    stats = dest / f'cpp-{label}.json'
    command = [str(solver.resolve()), str(k), str(text), '/dev/stdout', str(stats)]
    start = time.monotonic()
    rows = all_rows()
    proof_hash = hashlib.sha256()
    counts = {'nodes': 0, 'leaves': 0, 'largest': 0}
    seen = 0
    partial = archive.with_suffix('.part')
    with ExitStack() as stack:
        raw = stack.enter_context(partial.open('wb'))
        compressed = stack.enter_context(gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0, compresslevel=3))
        proc = stack.enter_context(subprocess.Popen(command, stdout=subprocess.PIPE))
        try:
            for line in proc.stdout:
                mask, tree = json.loads(line)
                assert seen < len(expected) and expected[seen] == mask and mask.bit_count() == k
                n, l = verify_tree(tree, mask, 40-k, rows)
                counts['nodes'] += n
                counts['leaves'] += l
                counts['largest'] = max(counts['largest'], n)
                proof_hash.update(line)
                compressed.write(line)
                seen += 1
                if seen % 50000 == 0:
                    print(label, seen, 'of', len(expected), 'verified', flush=True)
        except BaseException:
            proc.kill()
            raise
        assert proc.wait() == 0
    cpp = json.loads(stats.read_bytes())
    assert seen == cpp['profiles'] == len(expected) and all(cpp[x] == v for x,v in counts.items())
    with gzip.open(partial, 'rb') as stream:
        assert hashlib.file_digest(stream, 'sha256').hexdigest() == proof_hash.hexdigest()
    partial.replace(archive)
    receipt = dict(worker=os.getenv('GITHUB_SHA', 'local'), run=os.getenv('GITHUB_RUN_ID', 'local'),
                   population=k, suffix_bound=40-k, lanes=lanes, lane=lane, first=begin, stop=end,
                   total=size, checked=seen, catalogue_sha256=identity, **counts,
                   binary_sha256=digest(solver), proof_sha256=proof_hash.hexdigest(),
                   archive_sha256=digest(archive), bytes=archive.stat().st_size, command=command,
                   generation_and_integer_replay_seconds=time.monotonic()-start, formal_replay='pending')
    summary.write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps(receipt), flush=True)

def join(folder):
    result = {}
    run = os.environ['GITHUB_RUN_ID']
    worker = os.environ['GITHUB_SHA']
    for k, (total, identity) in CATALOGUES.items():
        reports = sorted((json.loads(p.read_bytes()) for p in folder.glob(f'summary-{k}-*.json')),
                         key=lambda r:r['lane'])
        assert reports and all(r['lanes'] == len(reports) for r in reports)
        previous = 0
        for index,r in enumerate(reports):
            assert r['worker'] == worker and r['run'] == run
            assert r['lane'] == index and r['population'] == k and r['suffix_bound'] == 40-k
            assert r['catalogue_sha256'] == identity and r['total'] == total
            assert r['first'] == previous and r['checked'] == r['stop']-previous > 0
            assert r['nodes'] == 2*r['leaves']-r['checked'] and r['bytes'] > 0
            archive = folder / f'physical-{k}-{index:02}.jsonl.gz'
            assert archive.stat().st_size == r['bytes'] and digest(archive) == r['archive_sha256']
            with gzip.open(archive, 'rb') as stream:
                assert hashlib.file_digest(stream, 'sha256').hexdigest() == r['proof_sha256']
            previous = r['stop']
        assert previous == total
        result[str(k)] = dict(profiles=total, nodes=sum(r['nodes'] for r in reports),
                              leaves=sum(r['leaves'] for r in reports), receipts=reports)
    record = dict(worker=worker, run=run, cases=result, formal_replay='pending')
    (folder/'complete.json').write_text(json.dumps(record, indent=2)+'\n')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest='mode', required=True)
    part = commands.add_parser('lane')
    for key in ('words','solver','dest'):
        part.add_argument(key, type=Path)
    part.add_argument('population', type=int, choices=CATALOGUES)
    part.add_argument('index', type=int)
    part.add_argument('lanes', type=int)
    commands.add_parser('join').add_argument('folder', type=Path)
    a = parser.parse_args()
    if a.mode == 'lane': run(a.words, a.solver, a.dest, a.population, a.index, a.lanes)
    else: join(a.folder)
