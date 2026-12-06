"""All symmetric actual five-label sheet neighborhoods, including both-axis deletion."""
from itertools import product
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
spec=spec_from_file_location('sheets',Path(__file__).with_name('verify-five-nonaxial-classes.py'))
sheets=module_from_spec(spec)
spec.loader.exec_module(sheets)
cases=0
for t,g,h in product((1,2,10),(1,2,10),(1,21)):
    v=t+g
    n=2*v+h
    if n<19:continue
    W={0,t,-t,v,-v}
    raw=sheets.deficit(W,n,axis_mask=set())
    reserved=sheets.deficit(W,n)
    expected=(5,18) if (t,g)==(1,1) else (0,6 if t==1 else 2)
    assert (raw,reserved)==expected
    cases+=1
assert cases==14
print('All 14 cyclic five-label types: no neighbors at ±1 costs at most 2, other noncontiguous shapes at most 6, and contiguous shapes at most 18.')
