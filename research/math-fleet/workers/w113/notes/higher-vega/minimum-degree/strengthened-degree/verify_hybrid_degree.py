"""Recompute the four Vega degree polytopes and every local corner certificate."""
import base64, hashlib, json, lzma
from fractions import Fraction as F
from pathlib import Path
from verify_segmented import segmented_case
from verify_refined_corners import verify

here = Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    gp = (here / 'segmented-priorities-v2.json').read_bytes()
    bp = (here / 'point-corners.json.xz.b64').read_bytes()
    pp = lzma.decompress(base64.b64decode(bp.strip(), validate=True))
    groups, points = json.loads(gp)['cases'], json.loads(pp)['cases']
    assert sorted((g['mu'],g['nu']) for g in groups)==[(0,0),(0,1),(1,0),(1,1)]
    assert sorted(c['index'] for c in points)==list(range(4,16))
    physical = {c['index']:verify(c) for c in points}
    profile = []
    total = 0
    for entry in groups:
        mu,nu=entry['mu'],entry['nu']
        result=segmented_case(mu,nu,entry['intervals'])
        total+=result['symmetric_scalar_checks']
        rows=[]
        for seg in result['segments']:
            l,r=seg['left'],seg['right']
            u=F(seg['upper'])
            method='group priorities'
            if (mu,nu)==(0,1) and l==r and l in physical:
                alt=F(physical[l]['upper'])
                if alt<u:
                    u,method=alt,'individual corner halves'
            assert u<F(399,20000), (mu,nu,l,r,u)
            rows.append({'left':l,'right':r,'upper':str(u),'method':method})
        profile.append({'variant':[mu,nu],'segments':rows,'maximum':str(max(F(r['upper']) for r in rows))})
    v=max(F(r['maximum']) for r in profile)
    out={'group_input_sha256':digest(gp),'point_input_sha256':digest(pp),
         'encoded_point_input_sha256':digest(bp),'variants':profile,
         'corner_certificates':list(physical.values()),'group_polarizations':total,
         'additional_literal_polarizations':sum(t['exact_polarizations'] for t in physical.values()),
         'all_indices_at_least_four':str(v),'strict_gap':str(F(1,50)-v)}
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__':
    main()
