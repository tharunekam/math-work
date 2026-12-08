"""Verify the covering counts for sites with at most two fresh spokes."""
import argparse,json
from pathlib import Path
import runpy

here=Path(__file__).resolve().parent
core=runpy.run_path(str(here/'three-old-spokes.py'))
weak=runpy.run_path(str(here/'weak-old-fibers.py'))


def verify(root,model):
    load=lambda filename:json.loads((root/filename).read_text())
    src=load('old-axes-'+model+'.json')
    old=load('old-axes-grade-'+model+'.json')
    records=list(core['combined_templates'](model,True))
    assert len(records)==src['words']==1480
    pins,_,_,_,_=core['geometry'](model)
    W=weak['weak_lines'](model)
    occupied=[sum(x*dy==y*dx for x,y in pins) for dx,dy,*_ in W]
    for i in src['generic']:
        (x,y,d)=records[i][1]
        assert any(x*dy==y*dx for dx,dy,*_ in W)
    # The marked sites are distinct, and each of the three weak lines contains
    # at most three sites of the original board. The center is on all three.
    generic_bound=5+9-sum(occupied)
    assert len(old['grades'])==len(src['exceptional'])==src['factors']
    assert {tuple(q['phase']) for q in old['grades']}=={tuple(q['phase']) for q in src['exceptional']}
    by_phase={tuple(q['phase']):q for q in old['grades']}
    d=load('weak-old-'+model+'.json')['fibers']
    if model=='ap':
        d+=load('weak-old-ap-small.json')['fibers']
    assert len(d)==len(by_phase) and len({tuple(q['phase']) for q in d})==len(d)
    assert all(tuple(q['phase']) in by_phase and not q.get('pending') for q in d)
    maximum=max([generic_bound]+[q['upper'] for q in d])
    assert maximum<17
    return dict(model=model,templates=len(records),generic_records=src['generic'],
                marked_weak_line_counts=occupied,generic_upper=generic_bound,
                algebraic_factors=len(d),largest_fiber=max(q['upper'] for q in d),
                uniform_upper=maximum,min_sites_with_three_fresh_at_order_17=17-maximum)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path)
    args=p.parse_args()
    print(json.dumps([verify(args.root,m) for m in ('ap','triangle')],separators=(',',':')))
