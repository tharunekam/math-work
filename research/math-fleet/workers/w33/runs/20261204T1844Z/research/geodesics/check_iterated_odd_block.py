"""Direct Q7 verification of composite oddness and the mean caveat."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction
from datetime import datetime,timezone
import hashlib,json
from check_odd_block_amplification import core,face_table
ROOT=Path(__file__).resolve().parent
parent=[[0]*4 for _ in range(16)]
for x in range(16):
    for i in range(4):
        y=x^(1<<i)
        gauge=(-1 if x==2 else 1)*(-1 if y==2 else 1)
        parent[x][i]=(-1)**((x&((1<<i)-1)).bit_count())*gauge
mu=[Fraction(sum(row[i]for row in parent),16) for i in range(4)]
assert mu==[Fraction(3,4),Fraction(-1,4),Fraction(1,4),Fraction(1,4)]
child=core(4,0)
result=[]
for z in range(128):
    blocks=[z&1,(z>>1)&15,(z>>5)&1,(z>>6)&1]
    x=sum((b.bit_count()%2)<<i for i,b in enumerate(blocks))
    result.append([parent[x][0],*[parent[x][1]*a for a in child[blocks[1]]],parent[x][2],parent[x][3]])
faces=face_table(result)
assert all(a[0]*a[1]*b[0]*b[1]==-1 for _,_,a,b in faces)
assert all(result[z][i]==result[z^(1<<i)][i]for z in range(128)for i in range(7))
mean=Fraction(sum(sum(row)for row in result),128)
assert mean==Fraction(3,4)
data={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
      'scope':'Explicit Q7 composite core; direct odd face, undirectedness, parent direction means and composite mean checks.',
      'parent_signed_direction_means':[str(x)for x in mu],'parent_signed_mean':str(sum(mu)),
      'child_signed_mean':'2','composite_signed_mean':str(mean),'composite_faces_checked':len(faces),
      'composite_endpoint_direction_checks':128*7,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(ROOT/'iterated-odd-block-checks.json').write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(data,indent=2))
