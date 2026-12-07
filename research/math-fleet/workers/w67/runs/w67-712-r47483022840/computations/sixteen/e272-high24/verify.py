"""Validate the complete H24 high-parent packet and replay its native searches."""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import threading

ROOT = Path(__file__).resolve().parent

def totals(text):
    return {key: int(value) for key, value in (item.split('=') for item in text.split())}

def validate():
    receipt = json.loads((ROOT / 'first-pass.json').read_text())
    for name, expected in receipt['sources'].items():
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected
    ordinary = gzip.decompress((ROOT / 'ordinary219.gz').read_bytes())
    selected = gzip.decompress((ROOT / 'selected219.gz').read_bytes())
    assert ordinary.count(b'\n') == 34458 and selected.count(b'\n') == 5581
    assert hashlib.sha256(selected).hexdigest() == receipt['filter']['sha256']
    counts = [list(map(int, line.split())) for line in gzip.decompress((ROOT / 'counts.tsv.gz').read_bytes()).splitlines()[1:]]
    assert [row[0] for row in counts] == list(range(5581))
    found = collections.Counter()
    digest = hashlib.sha256()
    previous = -1
    seen = set()
    with gzip.open(ROOT / 'orientations.tsv.gz', 'rb') as stream:
        for line in stream:
            index = int(line.split(b'\t', 1)[0])
            assert 0 <= index < 5581 and index >= previous
            if index != previous:
                seen.clear()
                previous = index
            assert line not in seen
            seen.add(line)
            found[index] += 1
            digest.update(line)
    assert all(found[index] == count for index, nodes, count in counts)
    assert sum(found.values()) == 1793257 and sum(nodes for index, nodes, count in counts) == 76516508
    assert digest.hexdigest() == receipt['enumeration']['sha256']
    aggregate = collections.Counter()
    for lane in receipt['restoration']['lanes']:
        assert lane['exit'] == 0
        aggregate.update(totals(lane['stdout']))
    assert dict(aggregate) == receipt['restoration']['totals']
    assert aggregate['rows'] == 1793257 and aggregate['valid'] == aggregate['distinct_words'] == 0
    return {'complete_input_types': 34458, 'selected_types': 5581, 'directed_rows': sum(found.values()),
            'directed_sha256': digest.hexdigest(), 'restoration': dict(aggregate)}

def replay():
    expected = json.loads((ROOT / 'first-pass.json').read_text())
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        compilers = [
            ['cc', '-pipe', '-O3', '-mpopcnt', ROOT / 'joint-filter.c', '-o', directory / 'filter'],
            ['c++', '-pipe', '-std=c++20', '-O3', ROOT / 'enumerate_rows.cpp', '-o', directory / 'enumerate'],
            ['c++', '-pipe', '-std=c++20', '-O3', '-mpopcnt', ROOT / 'restore.cpp', '-o', directory / 'restore'],
        ]
        for command in compilers:
            subprocess.run(list(map(str, command)), capture_output=True, check=True)
        selected = subprocess.run([directory / 'filter', '14', '0', '24'],
                                  input=gzip.decompress((ROOT / 'ordinary219.gz').read_bytes()),
                                  capture_output=True, check=True)
        assert selected.stdout == gzip.decompress((ROOT / 'selected219.gz').read_bytes())
        parents = directory / 'parents'
        parents.write_bytes(selected.stdout)
        lane_count = 4
        raw_files = [(directory / f'lane-{lane}.gz').open('wb') for lane in range(lane_count)]
        compressed = [gzip.GzipFile(fileobj=file, mode='wb', mtime=0) for file in raw_files]
        digest = hashlib.sha256()
        try:
            with parents.open('rb') as source, (directory / 'counts').open('wb') as error:
                process = subprocess.Popen([directory / 'enumerate', '121'], stdin=source,
                                           stdout=subprocess.PIPE, stderr=error)
                for line in process.stdout:
                    index = int(line.split(b'\t', 1)[0])
                    compressed[index % lane_count].write(line)
                    digest.update(line)
                assert process.wait() == 0
        finally:
            for stream in compressed:
                stream.close()
            for stream in raw_files:
                stream.close()
        assert digest.hexdigest() == expected['enumeration']['sha256']
        assert (directory / 'counts').read_bytes() == gzip.decompress((ROOT / 'counts.tsv.gz').read_bytes())
        records = [None] * lane_count
        failures = []
        def restore(lane):
            try:
                destination = directory / f'children-{lane}'
                command = [directory / 'restore', parents, '/dev/stdin', destination]
                with (directory / f'log-{lane}').open('wb') as output, (directory / f'error-{lane}').open('wb') as error:
                    process = subprocess.Popen(list(map(str, command)), stdin=subprocess.PIPE, stdout=output, stderr=error)
                    try:
                        with gzip.open(directory / f'lane-{lane}.gz', 'rb') as source:
                            while True:
                                block = source.read(1 << 18)
                                if not block:
                                    break
                                process.stdin.write(block)
                        process.stdin.close()
                        assert process.wait() == 0
                    except BaseException:
                        if process.poll() is None:
                            process.terminate()
                            process.wait()
                        raise
                if destination.stat().st_size:
                    (ROOT / f'unexpected-children-{lane}.gz').write_bytes(gzip.compress(destination.read_bytes(), mtime=0))
                assert destination.stat().st_size == 0
                records[lane] = totals((directory / f'log-{lane}').read_text())
            except BaseException as failure:
                failures.append((lane, repr(failure)))
        threads = [threading.Thread(target=restore, args=(lane,)) for lane in range(lane_count)]
        for thread in threads:
            thread.start()
        for thread in threads:
            thread.join()
        assert not failures, failures
        aggregate = collections.Counter()
        for record in records:
            aggregate.update(record)
        assert dict(aggregate) == expected['restoration']['totals']
        return {'filter': selected.stderr.decode().strip(), 'directed_sha256': digest.hexdigest(),
                'restoration': dict(aggregate), 'exit': 0}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    arguments = parser.parse_args()
    result = validate()
    if arguments.replay:
        result['native_replay'] = replay()
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
