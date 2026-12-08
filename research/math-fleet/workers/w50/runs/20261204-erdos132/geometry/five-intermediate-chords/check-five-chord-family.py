"""Verify all angular and calibrated seed receipts for each five-chord family."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,sys
def read(path):return json.loads(path.read_bytes())
def check(root,model):
    inv=read(root/f'inventory-{model}.json')
    ids=[d['seed'] for d in inv['classes'] if any(b['valid'] for b in d['branches'])]
    assert sorted(i for d in inv['classes'] for i in d['orbit'])==list(range(400))
    field=root/'calibrated';bindings=0;rad=0;deg=0;mx=0;phases=set();hist=Counter();pending=0
    ids_done=[]
    for i in ids:
        g=field/f'{model}-{i}-grades.json'
        if not g.exists():continue
        src=field/f'{model}-{i}-support.json'
        grade=read(g);proj=read(src);assert sha256(src.read_bytes()).hexdigest()==grade['support_sha256']
        assert proj['triples']==1 and proj['words_per_triple']==512
        assert [x['phase'] for x in proj['phases']]==[x['phase'] for x in grade['results']]
        ids_done.append(i)
        for t in grade['results']:
            bindings+=1;phases.add(tuple(t['phase']))
            if t.get('pending'):pending+=1;continue
            assert t['roots']==t['degenerate']+len(t['grades'])
            rad+=t['roots'];deg+=t['degenerate']
            for z in t['grades']:
                mx=max(mx,z['maximum'])
                for n,r,c in z['large']:
                    assert n>=17 and r>=2 and c>0
                    hist[n,r]+=c
    refined=root/f'refined-{model}.json'
    wc=read(refined if refined.exists() else root/f'cover-{model}.json')
    cert=wc.get('generic_certificate')
    generic_clear=wc['generic_upper']<17 or (cert is not None and cert['generic_witness'] is None)
    finite=wc['residual']
    weak_low=[];weak_high=[]
    if finite:
        lp=root/f'low-{model}-extended.json'
        if not lp.exists():lp=root/f'low-{model}.json'
        if lp.exists() and lp.stat().st_size:
            weak_low=read(lp)['results']
            assert [r['phase'] for r in weak_low]==finite
        for j,phase in enumerate(finite):
            wp=root/f'weak-{model}/{j}.json'
            if wp.exists():
                v=read(wp);assert v['phase']==phase
                weak_high.append(v)
    low_pending=len(finite)-sum(not t.get('pending') and all(b>=2 for a,b,c in t['large']) for t in weak_low)
    high_pending=len(finite)-sum(all(not a.get('pending_generic') and all(not t.get('pending') and all(all(b>=2 for n,b,c in g['large']) for g in t['grades']) for t in a['survivors']) for a in v['axes']) for v in weak_high)
    complete=len(ids_done)==len(ids) and pending==0 and generic_clear and low_pending==0 and high_pending==0
    return dict(model=model,templates=400,orbits=len(inv['classes']),admissible=len(ids),graded=len(ids_done),
                class_field_bindings=bindings,distinct_fields=len(phases),roots=rad,degenerate=deg,
                max_calibrated=mx,large_calibrated=[[n,r,c] for (n,r),c in sorted(hist.items())],
                calibrated_pending=pending,weak_generic_clear=generic_clear,weak_phase_grades=len(wc['grades']),
                weak_exceptional=len(finite),weak_low_pending=low_pending,weak_high_pending=high_pending,
                weak_low_max=max((t.get('maximum',0) for t in weak_low),default=0),
                weak_surviving_atoms=sum(len(a['survivors']) for v in weak_high for a in v['axes']),
                weak_atom_max=max((g['maximum'] for v in weak_high for a in v['axes'] for t in a['survivors'] for g in t.get('grades',[])),default=0),
                complete=complete)
if __name__=='__main__':
    root=Path(sys.argv[1]);print(json.dumps([check(root,int(i)) for i in sys.argv[2:]],separators=(',',':')))
