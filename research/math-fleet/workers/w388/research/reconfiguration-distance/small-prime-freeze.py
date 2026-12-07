from pathlib import Path
import runpy, json,sys,hashlib,time,numpy as np
D=Path(__file__).resolve().parent
dic=runpy.run_path(str(D/'conditional-rigidity.py'))
ps,private,cert=dic['primes'],dic['private'],dic['obstruct']
levels=list(map(int,sys.argv[1:]))or[12,16,20,24,32]
reports={}
for k in levels:
    t=time.monotonic();details=[]
    for j,q in enumerate(ps):
        S=private(q);rem=ps[j+1:]
        if len(S)<k:
            details.append([q,int(len(S)),0,False,'cardinality'])
            break
        for sz in [400,1200,3600]:
            if sz!=400 and len(S)<=sz//3:break
            # Deterministic initial subset, sufficient for a negative cover.
            h=cert(q,S[:sz],rem,k-1,3000)
            if h['impossible']:break
        details.append([q,int(len(S)),min(sz,int(len(S))),h['impossible'],h['calls']])
        if not h['impossible']:break
    reports[str(k)]={'changes':k,'minimum_not_ruled_out':details[-1][0],
                    'frozen_initial_primes':sum(bool(a[3]) for a in details),'details':details,
                    'seconds':round(time.monotonic()-t,3)}
    print(k,reports[str(k)]['minimum_not_ruled_out'],len(details)-1,round(time.monotonic()-t,2),flush=True)
    (D/'small-prime-freeze.json').write_text(json.dumps(reports,separators=(',',':'))+'\n')
