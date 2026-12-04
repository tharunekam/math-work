from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
from math import isqrt
from generate import curve

p=argparse.ArgumentParser()
p.add_argument('--out',required=True)
p.add_argument('logs',nargs='+')
args=p.parse_args()
report=[]
for name in args.logs:
    path=Path(name)
    rows=[]
    hits=[]
    actual=Counter()
    total_candidates=0
    total_filtered=0
    for line in path.read_text().splitlines():
        columns=line.split()
        family=columns[0]; k=int(columns[1])
        group=path.name.startswith('elliptic-')
        if family=='dujella4':
            a=(k*k-1)//6; b=3*a+1;c=24*a*a+12*a+1;given=[2,3,8]
        else:
            a=1;b,c,given=curve(family,k)
        if group:
            bound,candidates,count=map(int,columns[2:5]); witnesses=list(map(int,columns[5:]))
        else:
            bound,candidates,filtered,count=map(int,columns[2:6]);witnesses=list(map(int,columns[6:]))
            total_filtered+=filtered
        assert count==len(set(witnesses))==len(witnesses)
        for x in witnesses:
            v=(a*x+1)*(b*x+1)*(c*x+1)
            assert x>0 and isqrt(v)**2==v
        if count>=5 or (family=='double' and count>2):
            hits.append({'index':k,'coefficients':[a,b,c],'xs':witnesses})
        total_candidates+=candidates;actual[count]+=1;rows.append(k)
    report.append({'file':path.name,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),
                   'curves':len(rows),'parameter_min':min(rows),'parameter_max':max(rows),
                   'range_type':'elliptic-coefficient L1 radius' if group else 'exhaustive x upper bound',
                   'bound':bound,'group_vectors' if group else 'squarefree-sieve candidates':total_candidates,
                   'exact_square_tests_after_modular_filters':None if group else total_filtered,
                   'histogram_of_verified_witness_counts':dict(actual),'exceptional_rows':hits})
Path(args.out).write_text(json.dumps(report,indent=2)+'\n')
