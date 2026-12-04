"""Reproduce both exact coefficient audits and compare every classified case."""
import collections
import hashlib
import json
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent

def run(*flags):
    raw=subprocess.check_output([sys.executable, str(here/'audited_conic.py'),*flags])
    return json.loads(raw),hashlib.sha256(raw).hexdigest()

def cases(report):
    out=[]
    for group in report['records']:
        for degree,method,*extra in group['tested']:
            if not extra:
                outcome=method=='primitive' or method.startswith('power-of-')
            elif isinstance(extra[0],list):
                # A different choice of kernel generator can interchange the two signs.
                outcome=sorted(extra[0],key=lambda row:tuple(row))
            else:
                outcome=extra[0]
            out.append((group['subset'],group['sqrt_sign_at_zero'],degree,outcome))
    return out

def count(a):
    tests=a['kernel_checks']
    powers=[x for x in tests if x['method'].startswith('power-of-')]
    return {'verified_pairs':len(tests),'rational_coefficients':sum(x['matched_rational_coefficients'] for x in tests),
            'reused_powers':len(powers),'negative_relative_sign_even_exponents':sum(x['sign']==-1 and
             (x['d']//int(x['method'].split('-')[-1]))%2==0 for x in powers),
            'distinct_rational_signed_candidates':sum(x['rational_candidates_with_both_signs'] for x in a['records'])}

def main():
    reuse,rs=run();direct,ds=run('--no-reuse')
    old_raw=(here.parent/'conic.json').read_bytes();old=json.loads(old_raw)
    assert old['records']==reuse['records'] and old['surviving']==reuse['surviving']
    assert cases(reuse)==cases(direct)
    assert direct['surviving']==reuse['surviving'] and len(direct['surviving'])==1 and direct['surviving'][0]['regular_X']
    assert all(x['method']=='primitive' for x in direct['kernel_checks'])
    print(json.dumps({'original_commit':'637978b526ec653a6095d3ecba9b9ad3d3c2dedd',
          'original_census_sha256':hashlib.sha256(old_raw).hexdigest(),'power_audit_json_sha256':rs,
          'without_power_reuse_json_sha256':ds,'all_case_outcomes_agree':len(cases(direct)),
          'power_audit':count(reuse),'no_reuse_audit':count(direct),'regular_survivor':direct['surviving']},indent=2))
if __name__=='__main__':main()
