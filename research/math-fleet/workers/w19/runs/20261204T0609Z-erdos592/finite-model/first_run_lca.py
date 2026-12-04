"""Raw first leaves of every NONINITIAL owner run, with exact unbounded length.
No turn/finish protocol or greedy-height reduction is assumed."""
from collections import deque
from hashlib import sha256
import json
PAIRS=((0,1),(0,2),(1,2))
INC=(((0,0),(1,0)),((0,1),(2,0)),((1,1),(2,1)))
ZERO=(0,)*9

class FirstRun:
    def __init__(self,x,y,K):
        self.words=tuple(map(tuple,(x,y)));self.K=K
        self.c=len(x)+1;assert self.c>=2 and len(y)==self.c-2
        self.limit=2*self.c+1
        assert all(1<=h<=K for w in self.words for h in w)
    @staticmethod
    def count(r,side):return max(0,(r+1-side)//2-1)
    def step(self,z,owner,g):
        out=list(z);prior=False
        for j,(p,s) in enumerate(INC[owner]):
            r=z[p];prior|=r>=s+1
            # physical X opens; odd-numbered runs X, even-numbered Y
            if r==0 and s==1:return
            new=r==0 or (r-1)%2!=s
            nr=r+int(new)
            if nr>self.limit:return
            out[p]=nr
            n=self.count(r,s);nn=self.count(nr,s)
            goal=self.c-s;ix=3+2*owner+j
            if 0<n<goal:
                pending=max(z[ix],g);target=self.words[s][n-1]
                if pending>target:return
                if nn>n:
                    if pending!=target:return
                    pending=0
                out[ix]=pending
        if (g>0)!=prior:return
        return tuple(out)
    def explore(self,stop=True):
        past={ZERO:None};q=deque([ZERO]);edges=0;witness=None
        while q:
            z=q.popleft()
            if z[:3]==(self.limit,)*3:
                if witness is None:
                    cur=z;witness=[]
                    while past[cur] is not None:
                        cur,letter=past[cur];witness.append(letter)
                    witness.reverse()
                if stop:break
            for o in range(3):
                for g in range(self.K+1):
                    nxt=self.step(z,o,g)
                    if nxt is not None:
                        edges+=1
                        if nxt not in past:past[nxt]=z,(o,g);q.append(nxt)
        return past,edges,witness
    def direct(self,word):
        # Independent direct grouping and LCA computation, no state transitions.
        by=[[] for _ in range(3)];indexed=[]
        for o,g in word:
            assert 0<=o<3 and (g==0 if not by[o] else 1<=g<=self.K)
            indexed.append((o,len(by[o])));by[o].append(g)
        for p,(a,b) in enumerate(PAIRS):
            from itertools import groupby
            runs=[(o,list(it)) for o,it in groupby((e for e in indexed if e[0] in (a,b)),key=lambda e:e[0])]
            if len(runs)!=self.limit or runs[0][0]!=a:return False
            for side,o in enumerate((a,b)):
                inds=[r[0][1] for ow,r in runs if ow==o][1:]
                word=tuple(max(by[o][i+1:j+1]) for i,j in zip(inds,inds[1:]))
                if word!=self.words[side]:return False
        return True

if __name__=='__main__':
    rows=[]
    for x,y,K in [((2,3,4,3,2),(1,1,1,1),4),((1,2,3,2,1),(1,1,1,1),3)]:
        check=FirstRun(x,y,K);reachable,edges,w=check.explore()
        if w is not None:assert check.direct(w)
        states=sorted(reachable)
        rows.append(dict(X=x,Y=y,K=K,states=len(states),edges=edges,terminal=w is not None,
                         states_sha256=sha256(json.dumps(states,separators=(',',':')).encode()).hexdigest(),
                         witness=w))
    print(json.dumps(rows,indent=2))
