"""Regenerate both Z3 encodings and an independent represented witness at every input."""
import json
from math import isqrt
import hashlib
import sys
from datetime import datetime, timezone
from pathlib import Path
from height import run


def audit(lo, hi):
    """Check explicit prime witnesses by trial division, independently of the SMT sieve."""
    f = [0,1,1]
    while f[-1] <= hi:
        f.append(f[-1]+f[-2])
    rows = []
    for n in range(lo, hi+1):
        found = None
        for s, a in enumerate(f[2:],2):
            for t, b in enumerate(f[2:],2):
                p = n - a - b*b
                if p < 3:
                    break
                if p % 2 == 0 or a % 2 == b % 2 == 0:
                    continue
                if all(p % q for q in range(3,isqrt(p)+1,2)):
                    found = [n,s,t,p]
                    break
            if found is not None:
                break
        if found is None:
            raise ArithmeticError(f'Unrepresented input requires review: {n}')
        rows.append(found)
    return rows


if __name__ == '__main__':
    out = Path(__file__).resolve().parent
    records=[]
    for n, shifts, want in [(11,[2],'sat'),(5,[2],'unsat'),(7,[8],'sat')]:
        for encoding in ['mod','table']:
            r=run(n,n,1,toy=shifts,encoding=encoding)
            assert r['status']==want
            records.append(r)
    # q=3 must be available for residual 9 at n=11, without eliminating the
    # prime residual 3 at n=5. The shift 8 disqualifies n=11.
    for encoding in ['table','mod']:
        guard=run(5,11,1,toy=[2,8],encoding=encoding)
        assert guard['status']=='unsat'
        records.append(guard)
    # A window around F_55 triggers genuine changes to the admissible shift set.
    lo, hi = 139583862382, 139583862509
    for parity in (0,1):
        for enc in ('table','mod'):
            rec=run(lo,hi,parity,encoding=enc,timeout=6500)
            records.append(rec)
            (out/'results.json').write_text(json.dumps(records,indent=2)+'\n')
            print(parity,enc,rec['status'],rec['reason_unknown'],rec['height_transition_shifts'],flush=True)
            if rec['status']=='sat':
                raise ArithmeticError(f"Counterexample candidate preserved in results.json: {rec['model']}")
    rows=audit(lo,hi)
    (out/'independent-witnesses.json').write_text(json.dumps(dict(
        columns=['n','s','t','p'],low=lo,high=hi,rows=rows),separators=(',',':'))+'\n')

    names=['height.py','reproduce.py','results.json','independent-witnesses.json']
    (out/'run-receipt.json').write_text(json.dumps(dict(
        command='python3 reproduce.py', working_directory='height-smt',
        python=sys.version.split()[0], completed_utc=datetime.now(timezone.utc).isoformat(),
        expected_regressions_passed=8, verified_positive_witnesses=len(rows),
        sha256={name:hashlib.sha256((out/name).read_bytes()).hexdigest() for name in names}
    ),indent=2)+'\n')
