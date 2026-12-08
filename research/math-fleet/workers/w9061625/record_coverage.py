"""Bind successful independent native block checks to exact generated source and imports."""
import argparse,hashlib,json
from pathlib import Path

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('out',type=Path)
    ap.add_argument('--complete',action='store_true');a=ap.parse_args()
    d=Path(__file__).resolve().parent;q=d/'native-queue'
    prereq=json.loads((q/'00-final-packed-support.json').read_bytes())
    objects={m['name']:m['object_sha256'] for m in prereq['modules']}
    for m in prereq['modules']:
        assert m['compile']['exit']==m['checker']['exit']==0
        assert digest(d/(m['name']+'.lean'))==m['source_sha256']
    ranges=[];ordinary=set();roots=set()
    for pf in sorted(q.glob('highmem-zz-full-*.json')):
        r=json.loads(pf.read_bytes());m=r['modules'][0]
        if m['compile']['exit'] or m.get('checker',{}).get('exit')!=0:continue
        assert m['compile']['stdout']==m['compile']['stderr']==m['checker']['stdout']==m['checker']['stderr']==[]
        assert digest(d/(m['name']+'.lean'))==m['source_sha256']
        assert m['imports']['ChunkKernel']==objects['ChunkKernel'] and m['imports']['PackedCountsCore']==objects['PackedCountsCore']
        name=m['name'];typ=name[len('CertRange')];start=int(name[len('CertRange')+1:])
        size,limit=(64,10908) if typ=='O' else (8,1001)
        first=start*size;end=min((start+16)*size,limit)
        indices=set(range(first,end))
        if typ=='O':assert not indices&ordinary;ordinary|=indices
        else:assert not indices&roots;roots|=indices
        ranges.append(dict(name=name,interval=[first,end],source=m['source_sha256'],object=m['object_sha256'],
                           receipt_sha256=digest(pf),compile=m['compile'],kernel_replay=m['checker']))
    if a.complete:assert ordinary==set(range(10908)) and roots==set(range(1001))
    proof=d/'submission/proofs/oeis-a239207.R1.H1.lean'
    result=dict(proof_sha256=digest(proof),ordinary_prime_rows=len(ordinary),witness_indices=len(roots-{0,1}),
                coverage='half-open intervals',lean=prereq['lean_version'],support_receipt_sha256=digest(q/'00-final-packed-support.json'),
                ranges=ranges)
    a.out.write_text(json.dumps(result,indent=1)+'\n')
    print(result['ordinary_prime_rows'],result['witness_indices'],len(ranges))
if __name__=='__main__':main()
