import itertools, json
import numpy as np
from pathlib import Path
from collections import Counter
from functools import lru_cache
lib=__import__("runpy").run_path("forms-284.py"); gauss=lib["gauss"]
pw=[3**i for i in range(6)]
def coord(x):return [x//p%3 for p in pw]
def enc(v):return sum(p*int(a) for p,a in zip(pw,v))
D=np.array([coord(i) for i in range(729)],dtype=np.int16)
opp=np.array([enc((-v)%3) for v in D])
rep=np.minimum(np.arange(729),opp)
universe=np.array([i for i in range(1,729) if i==rep[i]])
labels=json.loads(Path("templates-284.json").read_text())
@lru_cache(None)
def canonical(X):
    i=gauss(D[list(X)].T)[1]
    if len(i)!=6:return None
    A=np.array([coord(X[j]) for j in i]);r=gauss(np.hstack([A,np.eye(6,dtype=int)]))[0]
    relative=D[list(X)]@r[:,6:]%3
    winners=[]
    for t in itertools.product((1,2),repeat=5):
        v=relative*np.array((1,*t))%3
        winners.append(tuple(int(x) for x in rep[v@np.array(pw)]))
    return min(winners)

def main():
    signs=Counter();keys=Counter();states=[]
    for line in Path("surviving-isotropic-284.txt").read_text().splitlines():
        n=list(map(int,line.split()));shape,mask,a,dim=n[:4];X=tuple(n[4:]);signs[shape]+=1
        signedrank=len(gauss(D[[*X[:13],X[a]]].T)[1])
        keys[shape,signedrank]+=1
        key=canonical(X)
        if key is not None and signedrank==6:states.append((shape,a,key))
    canon=sorted(set(states));print("unreduced",dict(signs),"dimensions",dict(keys),"normalized",len(canon),Counter(v[0] for v in canon))
    Path("rank6-canonical-284.json").write_text(json.dumps([dict(shape=s,negative=a,points=X) for s,a,X in canon])+"\n")
if __name__=="__main__":main()
