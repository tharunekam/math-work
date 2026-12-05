"""Reconstruct every shared-anchor SAT proof, preserving original LRAT bytes and source fingerprints."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import gzip
import json
import os
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"fiberproof"))
from physical import chain_proof

def digest(path):return sha256(path.read_bytes()).hexdigest()

def one(item):
    fixed,solver,checker,dest=item
    with TemporaryDirectory(dir=dest) as scratch:
        b=Path(scratch)
        plan,info,final,_=chain_proof(b,solver,checker,fixed)
        source_hashes={p.name:digest(p) for p in sorted(b.glob("*.lean"))}
        raw=(b/"positive.lrat").read_bytes()
        assert digest(b/"positive.lrat")==info['raw_lrat_sha256'] and digest(b/"original.cnf")==info['formula']
        packed=gzip.compress(raw,compresslevel=5,mtime=0)
        (dest/f'{fixed}.lrat.gz').write_bytes(packed)
        record=dict(fixed=fixed,source_files=source_hashes,final_module=final,generated_modules=sum(map(len,plan)),
                    raw_lrat_bytes=len(raw),compressed_bytes=len(packed),compressed_sha256=sha256(packed).hexdigest(),
                    numerical=info)
        (dest/f'{fixed}.json').write_text(json.dumps(record,indent=2)+'\n')
        return {k:record[k] for k in ('fixed','raw_lrat_bytes','compressed_bytes','generated_modules')} | info['resolution']

def inventory():
    root=HERE.parent/'unique/biclique_verified'
    meta=json.loads((root/'shared-anchors.json').read_bytes())
    masks=[r['even_anchor'] for r in meta['anchors']]
    words=[int(r.split()[0]) for r in (HERE.parent/'search/odd-maxima23.tsv').read_text().splitlines()]
    assert len(masks)==len(set(masks))==717 and len(set(words))==len(words)==2892
    assert all(any(m&word==m for m in masks) for word in words)
    assert all(sum(m&word==m for word in words)==r['support'] for m,r in zip(masks,meta['anchors'],strict=True))
    return masks,words

def main():
    cli=argparse.ArgumentParser();cli.add_argument('solver',type=Path);cli.add_argument('checker',type=Path)
    cli.add_argument('out',type=Path);cli.add_argument('--lane',type=int,required=True);cli.add_argument('--lanes',type=int,default=6)
    cli.add_argument('--sample',action='store_true')
    a=cli.parse_args();assert 0<=a.lane<a.lanes
    masks,words=inventory();lo=a.lane*len(masks)//a.lanes;hi=(a.lane+1)*len(masks)//a.lanes
    if a.sample:hi=min(hi,lo+2)
    selected=masks[lo:hi];out=a.out.resolve();out.mkdir(exist_ok=True,parents=True)
    args=[(m,a.solver.resolve(),a.checker.resolve(),out) for m in selected]
    with ProcessPoolExecutor(2) as pool:records=list(pool.map(one,args))
    assert [r['fixed'] for r in records]==selected
    result=dict(lane=a.lane,lanes=a.lanes,first=lo,stop=hi,worker=os.environ.get('GITHUB_SHA'),sample=a.sample,
                records=records,solver_commit="3ff42f04384489916f017acd6d5e7cbfa7257be7",
                checker_commit="2e3b2dc0ecf938addbd779d42877b6ed69d9a985",catalogue_words=len(words),
                totals={k:sum(r[k] for r in records) for k in
                    ('raw_lrat_bytes','compressed_bytes','resolutions','replayed_learned','generated_modules')},
                lean_status="sources regenerated and fingerprinted; group kernel replay pending")
    (out/f'lane-{a.lane}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result['totals']),flush=True)

if __name__=="__main__":main()
