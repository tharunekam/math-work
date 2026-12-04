"""Construct one symbolic two-row interface language for each minimum-six family."""
import hashlib
import json
from pathlib import Path
import sys
import time

from row_mdd import Relation
from symbolic_interfaces import enumerate_pairs, interface_language

def main():
    base, outdir = map(Path, sys.argv[1:])
    original = json.loads((base/'receipt.json').read_text())
    all_reports = []
    for receipt in original['cases']:
        label = receipt['family']
        catalogue = json.loads((base/('upper-'+label+'.json')).read_text())
        expected = receipt['projection']
        f = Relation(16)
        output = Relation(1)
        output.frontier_ids = {0}
        whole = 0
        occurrences = largest = peak = 0
        start = time.monotonic()
        for holes in catalogue['profiles']:
            root, _, live, _, _ = interface_language(f, output, holes)
            size = output.count(root)
            occurrences += size
            largest = max(largest, size)
            peak = max(peak, *map(len, live))
            whole = output.union(whole, root)
        generated = sorted(u+(v<<33) for u,v in enumerate_pairs(output,whole))
        assert len(generated) == output.count(whole)
        values = dict(profiles=len(catalogue['profiles']),distinct=len(generated),
                      occurrences=occurrences,largest=largest,peak=peak)
        for k,v in values.items():
            assert v==expected[k],(k,v,expected[k])
        for width in (17, 18):
            data=''.join(f'{n:0{width}x}\n' for n in generated).encode()
            sha=hashlib.sha256(data).hexdigest()
            if sha==expected['mask_sha256']:break
        assert sha==expected['mask_sha256'],(label,sha)
        output.frontier_ids.add(whole)
        report=dict(family=label,mask_sha256=sha,output_nodes=len(output.retained()),
                    frontier_nodes=len(f.retained()),post_memo=len(f.post_cache),
                    wall_seconds=time.monotonic()-start,**values)
        all_reports.append(report)
        print(json.dumps(report),flush=True)
        (outdir/'symbolic-six.json').write_text(json.dumps(all_reports,indent=2)+'\n')
if __name__=='__main__':main()
