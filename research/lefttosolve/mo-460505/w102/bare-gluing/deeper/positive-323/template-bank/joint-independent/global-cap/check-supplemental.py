"""Audit every actual signed cell and sparse conjunction in a canonically reconstructed packing."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import zlib

def load(path):return json.loads(path.read_bytes())

def neg(a):return 0 if a==0 else 3*neg(a//3)+(2*a)%3

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('defects','old-receipt','shortdomain','bank','expanded','selection','output'):
        p.add_argument('--'+name,type=Path,required=True)
    a=p.parse_args()
    table=dict(load(a.defects)['defects'])
    assert all(table[neg(r)]==s for r,s in table.items())
    facts={(d,t)for d,t in table.items()if d<neg(d)}
    bare_receipt=load(a.old_receipt)
    assert bare_receipt['known_projective_directions']==len(facts)
    masks=[]
    for name in ('nonvector','bose','pencil','symmetric','implication','conditional'):
        m=load(a.shortdomain/(name+'-forbidden-sums.json'))
        b=zlib.decompress(base64.b64decode(m['bitmask_zlib_base64'],validate=True))
        assert len(b)==(2187**2+7)//8 and hashlib.sha256(b).hexdigest()==m['bitmask_sha256']
        masks.append(b)
    banned=bytearray(len(masks[0]))
    for m in masks:
        for k,b in enumerate(m):banned[k]|=b
    for d in (750,778,806):
        k=d*2187+28;banned[k//8]|=1<<(k%8)
    assert sum(b.bit_count()for b in banned)==394514
    assert all(not(banned[(2187*d+t)//8]>>((2187*d+t)%8)&1)for d,t in facts)
    here=Path(__file__).resolve().parent
    C=load(a.bank/'forbidden-conjunctions.json')['clauses']+load(a.bank/'minimized-deeper-bank.json')['forbidden_conjunctions']+load(a.expanded)['forbidden_conjunctions']+load(here/'strong-four-host-clauses.json')['clauses']+[load(here/'four-portable-clause.json')]
    clauses={tuple(sorted(tuple(v)for v in item['required_extra_projective_defects']))for item in C}
    assert len(clauses)==156 and all(not(set(c)<=facts)for c in clauses)
    extra=[(d,350)for d in [786,1127,1447]]+[(d,765)for d in [127,865,911]]
    assert not(facts&set(extra))
    recent=load(here/'conditioned-root-66-closure.json')['wide_replay']['clauses'][0]['required_extra_projective_defects']
    assert not({tuple(f)for f in recent}<=facts)
    out={'verified_packing':bare_receipt,'six_masks_and_first_supplemental_exclusion':394514,
         'two_further_singleton_exclusions_scanned':extra,'portable_sparse_conjunctions':len(clauses),
         'new_eight_term_conjunction_checked':recent,'selection_sha256':hashlib.sha256(a.selection.read_bytes()).hexdigest()}
    a.output.write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
    print('Checked',len(facts),'assigned projective directions against all six masks, every one of 156 sparse conjunctions, and three latest supplementary clauses.')
if __name__=='__main__':main()
