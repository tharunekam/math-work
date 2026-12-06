"""Bound the regular order-16 layer in which every pair has codegree at most nine."""
import argparse
import concurrent.futures
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
ROW = re.compile(r'n=(\d+) target=(\d+) parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=(\d+)')

def enumerate_layer(n, e, source, output):
    run = subprocess.run([str(ROOT / 'cap9'), str(n), str(e), str(2**64-1), str(source),
                          '-', str(output)], capture_output=True, text=True, check=True)
    match = ROW.fullmatch(run.stdout.strip())
    assert match and int(match[1]) == n+1 and int(match[2]) == e and match[7] == '1'
    return dict(zip(('parents', 'nodes', 'pruned', 'links'), map(int, match.groups()[2:6])))

def run_batch(item):
    start, seeds = item
    with tempfile.TemporaryDirectory() as temporary:
        folder = Path(temporary)
        a,b,c = [folder / (name+'.txt') for name in ('13','14','15')]
        a.write_text(''.join(word+'\n' for word in seeds))
        stages = [enumerate_layer(13,219,a,b), enumerate_layer(14,273,b,c),
                  enumerate_layer(15,336,c,os.devnull)]
        assert stages[0]['parents'] <= len(seeds)
        assert all(stages[j]['parents'] <= stages[j-1]['links'] for j in (1,2))
        return {'start':start, 'end':start+len(seeds), 'stages':stages,
                'words_sha256':[hashlib.sha256(file.read_bytes()).hexdigest() for file in (a,b,c)]}

def inputs():
    with tarfile.open(ROOT/'173.tar') as archive:
        raw = gzip.decompress(archive.extractfile('verified13.masks.gz').read())
    assert hashlib.sha256(raw).hexdigest() == '1f02276acd28521b396c01ef25d4b48f2d1b4ca859b5078ae961e2faf4c2e2c7'
    small = []
    for offset in range(0,len(raw),36):
        bits = int.from_bytes(raw[offset:offset+36], 'little')
        assert bits.bit_count() == 173
        small.append(format(bits, '0286b')[::-1])
    large = (ROOT/'ordinary174.txt').read_text().splitlines()
    assert len(small)==13577 and len(large)==138
    return small+large

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--end', type=int, default=13715)
    args=parser.parse_args()
    words=inputs()
    assert 0 <= args.start < args.end <= len(words)
    work=[(a,words[a:min(a+40,args.end)]) for a in range(args.start,args.end,40)]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS','4'))) as pool:
        for result in pool.map(run_batch,work):
            print(json.dumps(result,separators=(',',':')),flush=True)
