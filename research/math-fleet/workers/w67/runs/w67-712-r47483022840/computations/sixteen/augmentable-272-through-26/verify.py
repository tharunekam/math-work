"""Reproduce the saturation census for 272 ordinary edges and 75 or more arcs."""
from hashlib import sha256
import argparse
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

def read(path):
    b=path.read_bytes()
    return gzip.decompress(b)if b.startswith(b'\x1f\x8b')else b
def stats(text):
    return {k:int(v)for k,v in re.findall(r'(\w+)=(\d+)',text)}
def main():
    p=argparse.ArgumentParser()
    p.add_argument('ordinary273',type=Path)
    p.add_argument('--observations',type=Path,help='read complete external census results and hash all intermediate rows')
    args=p.parse_args()
    base=Path(__file__).resolve().parent
    inp=read(args.ordinary273)
    digest=sha256(inp).hexdigest()
    assert len(inp.splitlines())==23712 and all(len(w)==455 and w.count(b'1')==273 for w in inp.splitlines())
    with tempfile.TemporaryDirectory()as tmp:
        d=Path(tmp)
        if args.observations:
            o=args.observations
            hits=read(o/'parents.gz');decide=stats((o/'filter.log').read_text())
            table=read(o/'replayed.log.gz');output=(o/'replayed.txt').read_bytes()
        else:
            for lang,exe,src in [('gcc','filter','joint-filter.c'),('g++','repair','repair.cpp')]:
                subprocess.run([lang,'-O3','-march=native',*(['-std=c++20']if lang=='g++'else[]),base/src,'-o',d/exe],check=True)
            test=subprocess.run([d/'filter','15','74','31'],input=inp,check=True,capture_output=True)
            hits=test.stdout;decide=stats(test.stderr.decode())
            run=subprocess.run([d/'repair','151',d/'results'],input=hits,check=True,capture_output=True)
            table=run.stdout;output=(d/'results').read_bytes()
    assert decide=={'parents':23712,'feasible':12808,'calls':1839213}
    highhash=sha256(hits).hexdigest()
    assert highhash=='427c7de67c5ef64265cb09930b0248974c1d9eb1cae28595050519f2de829a21'
    lines=table.decode().splitlines();assert lines[0]=='class\tnodes\torientations\tpreimages'
    rows=[list(map(int,l.split()))for l in lines[1:]]
    assert [r[0]for r in rows]==list(range(12808)) and all(len(r)==4 and r[2]>0 for r in rows)
    sums=[sum(r[i]for r in rows)for i in (1,2,3)]
    assert sums==[60789107,815922,0] and output==b''
    print(json.dumps(dict(ordinary_E273_types=23712,E273_roster_sha256=digest,E273_edge_deletions=23712*273,
        all_clauses=decide,filtered_roster_sha256=highhash,complete_per_type_output_sha256=sha256(table).hexdigest(),
        directed_search_nodes=sums[0],all_E273_assignments_at_A74_H31=sums[1],assignments_admitting_qualifying_repair=sums[2],
        augmentable_E272_models_at_A75_H26=0),indent=2))
if __name__=='__main__':main()
