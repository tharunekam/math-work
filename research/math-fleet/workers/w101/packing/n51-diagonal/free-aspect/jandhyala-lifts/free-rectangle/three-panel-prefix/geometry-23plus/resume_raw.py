"""Extend exact square placement searches from each individually verified root cursor."""
import json,re,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent
cases=(p/'unconstrained-23-28.in').read_text().splitlines()
logs=(p/'unconstrained-23-28.log').read_text().splitlines()
pat=re.compile(r'^(\d+) (\d+) (\w+) roots=(\d+) last=(-?\d+) interrupted=(-?\d+)')
plan=[]
for line,prior in zip(cases,logs,strict=True):
    a=line.split();idx,side,n=map(int,a[:3]); j,nodes,status,roots,last,inter=pat.match(prior).groups()
    assert idx==int(j)
    pieces=[(int(a[i+1]),int(a[i+2]),int(a[i],16)) for i in range(3,len(a),3)]
    pieces.sort(key=lambda t:(-min(t[:2]),-max(t[:2]),t[2]))
    ways=[1]+[0]*side
    for i,(w,h,_) in enumerate(pieces):
        s,l=sorted((w,h));new=ways.copy()
        for w in ((s,) if i==0 or s==l else (s,l)):
            for col in range(w,side+1):new[col]+=ways[col-w]
        ways=new
    total=ways[-1]
    if status=='exhausted':
        assert total==int(roots), (idx,total,roots)
        continue
    assert status=='partial' and int(inter)==int(last)+1 and int(inter)<total
    predicted=(total-int(inter))*int(nodes)/max(1,int(roots))
    plan.append(dict(id=idx,side=side,n=n,begin=int(inter),total=total,projected_next_states=round(predicted),line=line))
plan.sort(key=lambda c:c['projected_next_states'])
(p/'raw-continuation-plan.json').write_text(json.dumps([{k:v for k,v in c.items() if k!='line'} for c in plan],separators=(',',':'))+'\n')
print('24 complete roots crosschecked, 729 eligible. First estimates',[(x['id'],x['n'],x['projected_next_states']) for x in plan[:10]],flush=True)
budget=int(sys.argv[1]);maxcases=int(sys.argv[2]);out=p/'raw-continuation.log'
done={int(x.split()[0]) for x in out.read_text().splitlines() if ' cache=' in x} if out.exists() else set()
with out.open('a',buffering=1) as file:
    for a in plan[:maxcases]:
        if a['id'] in done:continue
        run=subprocess.run([str(p/'rigid'),str(budget),str(a['begin']),str(a['total'])],input=(a['line']+'\n').encode(),capture_output=True,check=True)
        item=run.stdout.decode().strip()
        file.write(item+'\n')
        if ' witness ' in item:
            print(item,flush=True)
            break
