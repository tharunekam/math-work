import sys,json
from pathlib import Path
from partial_physical_chart import build
root=Path(__file__).resolve().parent
seed,mask,tag=sys.argv[1:4]
s=json.load(open(root/'medium-seeds.json'))[int(seed)]
out=build(s,complete_secants=True,only_hosts=list(map(int,mask.split(',')))) if mask!='all' else build(s,complete_secants=True)
assert out
json.dump(out,open('/dev/shm/'+tag+'.json','w'),separators=(',',':'))
with open('/dev/shm/'+tag+'.txt','w') as f:
    print(len(out['free'])-1,len(out['constraints']),file=f)
    for c in out['constraints']:print(len(c),*[''.join(map(str,a)) for a in c],file=f)
print(seed,len(out['blocks']),len(out['free'])-1,len(out['constraints']))
