"""Verify disjoint native proof intervals and their coverage of the original 23-point list."""
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
from replay import inventory

def main(work):
    masks,words=inventory();records=[]
    lanes=[json.loads((work/f'lane-{i}.json').read_bytes()) for i in range(6)]
    for i,lane in enumerate(lanes):
        assert lane['worker']==os.environ['GITHUB_SHA'] and not lane['sample'] and lane['lane']==i and lane['lanes']==6
        assert (lane['first'],lane['stop'])==(i*717//6,(i+1)*717//6)
        assert [r['fixed'] for r in lane['records']]==masks[lane['first']:lane['stop']]
        assert all(r['replayed_learned'] and r['resolutions'] and r['compressed_bytes'] for r in lane['records'])
        records.extend(lane['records'])
    assert len(records)==717
    ordered='\n'.join(str(x) for x in sorted(words))+'\n'
    result=dict(worker=os.environ['GITHUB_SHA'],anchors=len(records),covered_words=len(words),
                catalogue_sha256=sha256(ordered.encode()).hexdigest(),lane_count=6,
                totals={k:sum(l['totals'][k] for l in lanes) for k in lanes[0]['totals']},
                scope='717 independently checked positive-LRAT refutations for the odd population threshold 18 under the listed even supports',
                kernel_replay='pending')
    (work/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(result)

if __name__=='__main__':main(Path(sys.argv[1]))
