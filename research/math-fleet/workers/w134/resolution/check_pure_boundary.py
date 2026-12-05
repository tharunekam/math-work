"""Check the unordered pure-literal boundary of each exact trimmed RUP antecedent set."""
from pathlib import Path
import gzip,sys,json
def sets(ls):
    p=n=0
    for x in ls:
        if x>0:p |= 1<<(x-1)
        elif x<0:n |= 1<<(-x-1)
    return p,n
a,b=map(Path,sys.argv[1:]);db={}
for l in a.read_text().splitlines():
 if l and l[0] not in 'cp':db[len(db)+1]=sets(map(int,l.split()[:-1]))
n=miss=0
with gzip.open(b,'rt') as f:
 for l in f:
    z=list(map(int,l.split()));i=z.index(0,1);p,q=sets(z[1:i]);u=v=0
    for j in z[i+1:-1]:
        a,b=db[j];u|=a;v|=b
    both=u&v;un=(u^both,v^both);miss+=(un!=(p,q));n+=1;db[z[0]]=p,q
print(json.dumps(dict(learned=n,unequal=miss),indent=2))
