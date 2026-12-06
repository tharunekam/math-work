"""Cross-check universal prime-cover certificates and collect exact finite cutoffs."""

import importlib.util
import json
import subprocess
import sys
from pathlib import Path

src=Path(__file__).with_name("optimal-divisor-windows.py")
spec=importlib.util.spec_from_file_location("exact",src);exact=importlib.util.module_from_spec(spec);spec.loader.exec_module(exact)
solver,public,output=sys.argv[1],Path(sys.argv[2]),Path(sys.argv[3])
out=json.loads(output.read_text()) if output.exists() else {}
for key,r in json.loads(public.read_text()).items():
    if key in out:continue
    m,parity,b=r['m'],r['parity'],r['bound']
    points=[h for h in exact.eligible_shifts(b) if h%2!=parity]
    cls=r['classes'];assert len(points)==r['points'] and points[-1]==b
    assert len(cls)<=m and len(set(q for q,a in cls))==len(cls)
    assert all(exact.is_prime(q) and q%2 and 0<=a<q for q,a in cls)
    assert all(any(h%q==a for q,a in cls) for h in points[:-1])
    assert all(b%q!=a for q,a in cls)
    assert list(exact.crt([(2,parity)]+cls))==r['obstruction']
    raw=subprocess.check_output([solver],input=' '.join(map(str,[m,parity,b,*points]))+'\n',text=True)
    failures={}
    for line in raw.splitlines():
        n,*colors=map(int,line.split());assert n%2==parity and len(colors)<=m
        assert all(exact.is_prime(p) for p in colors)
        assert all(any((n-h)%p==0 for p in colors) for h in points if h+3<=n)
        failures[n]=colors
    last=max(failures)
    assert last<b
    out[key]={**r,"first_uniform_input":last+2,"last_failure":last,"last_colors":failures[last],
        "finite_successes_before_last_failure":[n for n in range(parity,last,2) if n not in failures],
        "finite_tested_through":b+2-(b+2-parity)%2}
    t=output.with_suffix('.tmp');t.write_text(json.dumps(out,indent=2)+'\n');t.replace(output)
    print(key,b,last+2,failures[last],flush=True)
