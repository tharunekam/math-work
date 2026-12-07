"""Stream complete H25 orientations directly into the saturated E272 restorer."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
BATCH_SIZE = 64


def parse_totals(text):
    return {key: int(value) for key, value in (part.split('=') for part in text.split())}


def batch(start, parents, source_hashes):
    selected = b''.join(parents[start:start + BATCH_SIZE])
    beginning = time.monotonic()
    with tempfile.TemporaryDirectory(dir=ROOT) as temporary:
        directory = Path(temporary)
        old = directory / 'parents'
        old.write_bytes(selected)
        children = directory / 'children'
        digest = hashlib.sha256()
        total = 0
        with old.open('rb') as source, (directory / 'enumeration').open('wb') as counts, \
                (directory / 'restoration').open('wb') as output, \
                (directory / 'progress').open('wb') as progress:
            restoration = subprocess.Popen(
                [str(ROOT / 'restore'), str(old), '/dev/stdin', str(children)],
                stdin=subprocess.PIPE, stdout=output, stderr=progress)
            enumeration = subprocess.Popen(
                [str(ROOT / 'enumerate'), '120'], stdin=source,
                stdout=subprocess.PIPE, stderr=counts)
            try:
                for line in enumeration.stdout:
                    restoration.stdin.write(line)
                    digest.update(line)
                    total += 1
                restoration.stdin.close()
                assert enumeration.wait() == 0
                assert restoration.wait() == 0
            except BaseException:
                for process in (enumeration, restoration):
                    if process.poll() is None:
                        process.terminate()
                        process.wait()
                raise
        rows = [list(map(int, line.split()))
                for line in (directory / 'enumeration').read_text().splitlines()[1:]]
        assert [record[0] for record in rows] == list(range(len(parents[start:start + BATCH_SIZE])))
        assert sum(record[2] for record in rows) == total
        restored = parse_totals((directory / 'restoration').read_text())
        assert restored['rows'] == total
        child_bytes = children.read_bytes()
        assert child_bytes.count(b'\n') == restored['distinct_words']
        if child_bytes:
            (ROOT / f'children-{start:05d}.gz').write_bytes(gzip.compress(child_bytes, mtime=0))
        return {
            'start': start,
            'parents': len(rows),
            'parent_sha256': hashlib.sha256(selected).hexdigest(),
            'orientation_sha256': digest.hexdigest(),
            'per_class': rows,
            'restoration': restored,
            'child_sha256': hashlib.sha256(child_bytes).hexdigest(),
            'source_sha256': source_hashes,
            'seconds': round(time.monotonic() - beginning, 3),
            'exit': 0,
        }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('lane', type=int)
    parser.add_argument('lanes', type=int)
    arguments = parser.parse_args()
    source_hashes = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                     for name in ('enumerate.cpp', 'restore.cpp', 'run.py')}
    raw = gzip.decompress((ROOT / 'parents.gz').read_bytes())
    parents = raw.splitlines(keepends=True)
    assert len(parents) == 32684
    assert hashlib.sha256(raw).hexdigest() == 'e6c35c5b31700ee690d6a7e1d5f1096189099be1de6d42f632a155ab46002d09'
    path = ROOT / f'lane-{arguments.lane}-of-{arguments.lanes}.jsonl'
    previous = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
    assert all(record['source_sha256'] == source_hashes and record['exit'] == 0 for record in previous)
    done = {record['start'] for record in previous}
    with path.open('a') as output:
        for index, start in enumerate(range(0, len(parents), BATCH_SIZE)):
            if index % arguments.lanes != arguments.lane or start in done:
                continue
            result = batch(start, parents, source_hashes)
            output.write(json.dumps(result, separators=(',', ':')) + '\n')
            output.flush()
            print(json.dumps({key: result[key] for key in ('start', 'parents', 'restoration', 'seconds')}), flush=True)


if __name__ == '__main__':
    main()
