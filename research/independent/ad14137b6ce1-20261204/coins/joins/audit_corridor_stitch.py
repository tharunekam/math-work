"""Private frozen replay, including all middle rows and three exit-dimension guards."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
from tempfile import TemporaryDirectory
from shutil import copyfile
import subprocess
root=Path(__file__).resolve().parent
fixed='middle-startup-receipt-16-79.json';stitched='corridor-stitch-H80.json'
choices='middle-startup-choices-16-79.json'
def load(n):return json.loads((root/n).read_bytes())
def digest(p):return sha256(p.read_bytes()).hexdigest()
pins={choices:'516b544c62199cec4da492513d2c706b5cba2a01dba6cd2b4139107bbfc12dc9',
      fixed:'21b6f8828f742f8ea830ac6818f1c88b271d9d58e578d558d1e6d588ff5eb005',
      stitched:'cee5478e54b08ef0c5ff7d9cc453fbf6ce22fd6fb3a68015041dd2530154ba84'}
assert all(digest(root/k)==v for k,v in pins.items())
from verify_sequential_startup import starting_rooms,bridge_guard
rooms=starting_rooms()
for q,table in load('sequential-startup-through-15.json')['rows'].items():
    rooms[int(q)]={int(j):F(r['room']) for j,r in table.items()}
slabs=load('finite-pressure-slab-80-327-step1.json')['height_rows']
minc=min(v['least_loss'] for v in slabs)
H=80
lows=load(fixed)['heights'];all_base=[];restricted=[]
for q in range(3,H):
    # Taking a dyadic subsequence lets a finer ray use any coarser proven dimension.
    j=min(2*H+q+2,H+2*q,minc+2+bridge_guard(q))
    assert j>=3*q+1
    for cutoff,out in ((j,restricted),(3*q+1,all_base)):
        if q>=16:room=F(lows[str(q)]['room'])
        else:
            usable=[v for k,v in rooms[q].items() if k<=cutoff]
            if 64*q<=7*cutoff:usable.append(F(3,64))
            room=min(usable)
        out.append((room,q))
slab=sum(F(x['charge']) for x in slabs)
tail=F(json.loads((root.parent/'weighted-tail/transient-startup-receipt.json').read_bytes())['all_high_stage_sum'])
assert max(all_base)[1]==9 and max(restricted)[1]==79
summary=load(stitched)
assert sum(x['rows'] for x in lows.values())==18638
assert max(all_base)[0]==F(summary['explicit_base']) and max(restricted)[0]==F(summary['restricted_base'])
assert max(max(all_base)[0],slab+max(max(restricted)[0],F(3,64)))+tail==F(summary['total'])<1
with TemporaryDirectory() as tmp:
    coins=Path(tmp)/'coins';j=coins/'joins';j.mkdir(parents=True)
    for p in root.parent.iterdir():
        if p.is_dir() and p.name!='joins':(coins/p.name).symlink_to(p)
    for p in root.iterdir():
        if not p.is_file() or p.name in (fixed,stitched):continue
        if p.suffix=='.py':copyfile(p,j/p.name)
        else:(j/p.name).symlink_to(p)
    for cmd,dest in ((['verify_middle_startup.py','79'],fixed),(['stitch_startup.py','80'],stitched)):
        result=subprocess.run(['python3',*cmd],cwd=j,capture_output=True,text=True)
        if result.returncode:raise RuntimeError(result.stderr)
        assert (j/dest).read_bytes()==(root/dest).read_bytes(),dest
print('byte-identical rows',sum(x['rows'] for x in lows.values()),'restricted peak',max(restricted),'direct peak',max(all_base),'total',float(F(summary['total'])))
