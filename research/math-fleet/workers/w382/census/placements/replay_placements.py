"""Recheck the dense-window spectrum, starting with only the archive and three C++ sources."""
import collections
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import time

source = Path(__file__).resolve().parent
archive = Path(sys.argv[1]).resolve()
receipt = Path(sys.argv[2]).resolve()
started = time.monotonic()
def digest(data):
    return hashlib.sha256(data).hexdigest()
def run(*args):
    result = subprocess.run(args, check=True, stdout=subprocess.PIPE)
    return result.stdout
def rows(data, fields):
    last = -1
    for line in data.splitlines():
        parts = line.split()
        assert len(parts) == fields
        w = int(parts[0])
        assert w > last
        last = w
        yield [w, *parts[1:]]
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    names = ['18.tsv','19.tsv','all-placements.tsv','placement-maxima.tsv','placement-certificates.tsv']
    with tarfile.open(archive,'r:xz') as tar:
        assert sorted(tar.getnames()) == sorted(names)
        data = {name:tar.extractfile(name).read() for name in names}
    for name in ['rebuild_dense_inputs','dense_placements','check_gap']:
        run('c++','-std=c++20','-O2',source/(name+'.cpp'),'-o',work/name)
    ranks = work/'small.bin'
    run(work/'rebuild_dense_inputs', ranks, work/'18.tsv', work/'19.tsv')
    for name in names[:2]:
        assert (work/name).read_bytes() == data[name]
    placements = run(work/'dense_placements', work/'18.tsv', work/'19.tsv')
    assert placements == data[names[2]]
    counts = collections.Counter()
    attained = []
    for (w, placements), (v, count, right), (u, upper, _) in zip(
        rows(placements,2),rows(data[names[3]],3),rows(data[names[4]],3),strict=True
    ):
        assert w == v == u and w.bit_count() == 21 and w < 2**45
        assert int(placements) == sum(1<<i for i in range(13) if ((w>>i)&(2**33-1)).bit_count()>=18)
        k, r = int(count), int(right)
        assert r < 2**45 and r.bit_count() == k == int(upper)
        board = (r<<45) | w
        assert all(board & (board>>d) & (board>>(2*d)) & (board>>(3*d)) == 0 for d in range(1,30))
        counts[k] += 1
        if k == 19: attained.append(w)
    path = work/'placement-certificates.tsv'
    path.write_bytes(data[names[4]])
    output = run(work/'check_gap', ranks, path).decode().strip()
    assert output.endswith(' cases 7438 nodes 3538294 leaves 1772866')
    assert counts == {14:11,15:1279,16:3512,17:2383,18:248,19:5}
    evidence = dict(scope='Finite certificate replay with independently reconstructed ranks and populations',
        cpp_version=run('c++','--version').decode().splitlines()[0],
        compile_flags=['-std=c++20','-O2'], histogram=dict(sorted(counts.items())),
        attaining_left_halves=attained, checker=output, exit_status=0,
        archive_sha256=digest(archive.read_bytes()), rank_table_sha256=digest(ranks.read_bytes()),
        source_sha256={name:digest((source/name).read_bytes()) for name in
            ['replay_placements.py','rebuild_dense_inputs.cpp','dense_placements.cpp','check_gap.cpp']},
        files_sha256={name:digest(d) for name,d in data.items()},elapsed_seconds=round(time.monotonic()-started,2))
    receipt.write_text(json.dumps(evidence,indent=2)+'\n')
    print(output,dict(sorted(counts.items())),flush=True)
