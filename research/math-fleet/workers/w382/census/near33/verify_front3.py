"""Compare all upper certificates with their independent 90-site equality witnesses."""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import subprocess
import tarfile
import tempfile

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('rank_table', type=Path)
    cli.add_argument('checker', type=Path)
    cli.add_argument('data', type=Path)
    args=cli.parse_args()
    root=args.data.resolve()
    canonical=root/'windows18.tsv'
    temp=tempfile.TemporaryDirectory()
    canonical_inputs=root/'front3-exact.tar.xz'
    assert digest(canonical_inputs)=='2f49a91521828af18e27b7e23b5586bb701ac45341dde699ec3bfbf1fe4f1757'
    directory=Path(temp.name)
    with tarfile.open(canonical_inputs,'r:xz') as a:
        names=['front3-maxima.tsv','front3-exact.tsv']
        assert sorted(a.getnames())==sorted(names)
        for name in names:
            (directory/name).write_bytes(a.extractfile(name).read())
    positive=directory/'front3-maxima.tsv'
    proofs=directory/'front3-exact.tsv'
    expected={int(line.split()[0]) for line in canonical.read_text().splitlines()}
    assert len(expected)==1303
    assert digest(args.rank_table)=='e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5'
    witnesses={int(w):(int(k),int(c)) for w,k,c in
               (line.split() for line in positive.read_text().splitlines())}
    limits={int(w):(int(k),code) for w,k,code in
            (line.split() for line in proofs.read_text().splitlines())}
    assert len(positive.read_text().splitlines())==len(proofs.read_text().splitlines())==1303
    assert set(witnesses)==set(limits)==expected
    histogram=Counter()
    for w,(k,c) in witnesses.items():
        assert w.bit_count()==21 and (w&4095).bit_count()<=3 and w.bit_length()<=45
        assert k==c.bit_count()==limits[w][0] and c.bit_length()<=45
        board=w|(c<<45)
        for d in range(1,30):
            assert not (board&(board>>d)&(board>>(2*d))&(board>>(3*d)))
        histogram[k]+=1
    cmd=[str(args.checker.resolve()),str(args.rank_table.resolve()),str(proofs)]
    result=subprocess.run(cmd,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    assert 'cases 1303 nodes' in result.stdout and 'leaves' in result.stdout
    print(json.dumps(dict(command=cmd,exit_status=result.returncode,checker_stdout=result.stdout,
         left_population=21,outer_prefix_width=12,outer_prefix_population_limit=3,
         right_maximum_histogram=dict(sorted(histogram.items())),sources={p.name:digest(p) for p in
         (canonical,positive,proofs,canonical_inputs)},rank_table_sha256=digest(args.rank_table),
         maximum_total=21+max(histogram),attaining_left_halves=sorted(w for w,(k,c) in witnesses.items() if k==max(histogram)),
         scope='Finite certificate replay and direct witnesses. The Lean proof for this entire class is pending.'),
         indent=2))
if __name__=='__main__':
    main()
