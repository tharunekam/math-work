"""Rebuild the complete native frontier-6 witness using all 32 byte-bound patch receipts."""
from pathlib import Path
import gzip
import hashlib
import json
import struct

HERE = Path(__file__).resolve().parent
TARGET = HERE / 'strongest/hitting/complete-shifts/full-projection'
SOURCE = HERE.parent / 'complete-checked'
SHA = lambda raw: hashlib.sha256(raw).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def stitch():
    summary = read(TARGET / 'summary.json')
    refs = []
    def node(tag):
        if len(tag) == 6:
            receipt = TARGET / (tag + '.json')
            assert SHA(receipt.read_bytes()) == summary['delta_receipts'][tag]
            rec = read(receipt)
            original = gzip.decompress((SOURCE / (tag + '.ptree.gz')).read_bytes())
            assert SHA(original) == rec['source_raw_sha256']
            segments = []
            end = 0
            for a,b in sorted(rec['delta_ranges']):
                assert end <= a < b-1 and b <= len(original)//2
                segments.extend((original[2*end:2*a], b'\0\0'))
                end = b
            segments.append(original[2*end:])
            rebuilt = b''.join(segments)
            assert SHA(rebuilt) == rec['output_raw_sha256'] and len(rebuilt) == 2*rec['retained_operations']
            refs.append(rec)
            return original,rebuilt,rec['signed_guard']
        parent = read(SOURCE / (tag + '-joined.json'))
        pivot = parent['split_dimacs']
        yes,ynew,yg = node(tag+'T')
        no,nnew,ng = node(tag+'F')
        assert sorted(yg) == sorted([pivot]+parent['guard'])
        assert sorted(ng) == sorted([-pivot]+parent['guard'])
        last = struct.pack('<H',pivot)
        return yes+no+last,ynew+nnew+last,parent['guard']
    prior,rebuilt,guard = node('r')
    assert len(refs) == 32 and SHA(prior) == summary['source_sha256']
    assert len(rebuilt) == 2*summary['reduced_operations']
    return dict(guard=guard, source_tree_sha256=SHA(prior), projected_tree_sha256=SHA(rebuilt),
                source_operations=len(prior)//2, projected_operations=len(rebuilt)//2,
                source_conflicts=(len(prior)//2+1)//2, projected_conflicts=(len(rebuilt)//2+1)//2,
                replaced_subtrees=sum(len(r['delta_ranges']) for r in refs), used_children=32,
                distinct_AP_hitting_certificates=23,
                prior_source_AP_clauses=418, conflicts_saved=(len(prior)-len(rebuilt))//4)
if __name__ == '__main__':
    print(json.dumps(stitch(),indent=2))
