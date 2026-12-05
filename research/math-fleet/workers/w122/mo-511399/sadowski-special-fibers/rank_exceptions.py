"""Read every recorded rank and identify the curves requiring independent arguments."""
from stream_wide import data_index,root,rank_rows,rows
from wide_proof import verified_model

models=data_index()
ix={tuple(r['abc']):i for i,r in enumerate(models)}
allrows={}
for shard in range(8):
    for r in rank_rows(root,shard):
        k=tuple(r['abc'])
        assert k not in allrows
        allrows[k]=r
print('rank curves',len(allrows),len(ix),flush=True)
assert ix.keys()==allrows.keys()
for p in root.glob('wide-recovery-*.jsonl'):
    for r in rows(p):
        if r['uniform_bounds_passed']:allrows[tuple(r['abc'])]=r
special=[]
for abc,r in allrows.items():
    if r['upper']==r['lower']==len(r['reduced']):
        try:
            if r['uniform_bounds_passed'] or verified_model(r,9,10,150,60):continue
        except (ArithmeticError,ValueError,AssertionError):pass
    special.append([ix[abc],abc,r['lower'],r['upper'],len(r['reduced'])])
print('exceptional',sorted(special))
print('unresolved',sorted(x for x in special if not (root/f'wide-independent-complete-{x[0]}.json').is_file()))
