"""Replay ordinary 220 -> 273 -> 336 extension chains from all 286 parents."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ROW = re.compile(r'n=(\d+) target=(\d+) parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=(\d+)')

def link(n, count, source, output):
    command = [str(ROOT / 'enumerate'), str(n), str(count), '18446744073709551615',
               str(source), '-', str(output)]
    result = subprocess.run(command, check=True, capture_output=True, text=True)
    fields = ROW.fullmatch(result.stdout.strip())
    assert fields and int(fields[1]) == n + 1 and int(fields[2]) == count and int(fields[7]) == 1
    return dict(zip(('parents', 'nodes', 'pruned', 'links'), map(int, fields.groups()[2:6])))

def evaluate(item):
    index, word = item
    assert len(word) == 364 and word.count('1') == 220
    with tempfile.TemporaryDirectory() as temporary:
        source = Path(temporary, 'base.txt')
        children = Path(temporary, 'children.txt')
        source.write_text(word + '\n')
        first = link(14, 273, source, children)
        second = link(15, 336, children, os.devnull)
        assert first['parents'] == 1 and first['links'] == second['parents']
        return {'i': index, 'first': first, 'second': second,
                'labelled_word_digest': hashlib.sha256(children.read_bytes()).hexdigest()}

if __name__ == '__main__':
    words = (ROOT / 'ordinary220.txt').read_text().splitlines()
    assert len(words) == 286
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS','4'))) as pool:
        for row in pool.map(evaluate, enumerate(words)):
            print(json.dumps(row, separators=(',', ':')), flush=True)
