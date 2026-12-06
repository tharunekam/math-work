import functools,itertools,sys
from collections import Counter
from pathlib import Path
import json
from verify_dual import check
H=int(sys.argv[1]); f=Path(f'single-dual-{H}.json');cert=json.loads(f.read_text())
P={11:[[-2]+[-1]*3+[0]*12,[-1]*6+[0]*9+[1]],12:[[-1]*5+[0]*11]}[H]
def solve(row):
    p,hit,m,*xyz=row
    T=[xyz[i:i+4] for i in (0,4,8)]
    B=sum(t[0] for t in T);G=sum(t[3] for t in T);nt=sum(t[1] for t in T)
    DS=nt-hit; singles=2*hit-nt
    us=[t[2] for t in T];ws=[5*b-17-h-u*(u+1)//2-g for b,h,u,g in T]
    ints=[9-b-u for b,h,u,g in T];outs=[6+u for u in us]
    ps=P[p][:];outside=ps[:]
    for u in us:outside.remove(u)
    values=sorted(set(outside));ut=[outside.count(u) for u in values];columns=[]
    target=ut+[58-B,7-G,3*H-nt,DS,2*singles,m]+ints+outs+ws
    maxeq=len(target);lower=[max(0,6-T[i][3]-T[j][3],11*(T[i][3]+T[j][3])-54) for i,j in [(0,1),(0,2),(1,2)]]
    bound=T[0][1],T[1][1],T[2][1];slack=B+H-hit-20
    for k,u in enumerate(values):
      wr=outside[:];wr.remove(u);pp=ps[:];pp.remove(u)
      for b in range(2,7):
       n=9-b-u
       for g in range(1+min(4-u,7-G)):
        for h in range(H-1):
          w=5*b-17-h-u*(u+1)//2-g
          if not sum(pp[:n])<=w<=sum(pp[-n:]) or 5*b>29+g-(H-h):continue
          for marks in itertools.product(range(3),repeat=3):
           I=[int(x==1) for x in marks];O=[int(x==2) for x in marks]
           count=sum(I);rev=sum(O);z=3-count-rev
           if n<rev or 6+u<count:continue
           left=n-rev;weight=w-sum(x*y for x,y in zip(us,O))
           if not sum(wr[:left])<=weight<=(sum(wr[-left:]) if left else 0):continue
           pair=[I[i]*I[j] for i,j in [(0,1),(0,2),(1,2)]]
           for e in itertools.product(range(2),repeat=3):
            d=sum(e)
            if d>min(DS,h) or (count<2 and d==0) or any(x*y for x,y in zip(e,pair)):continue
            for L in range(min(h-d,singles)+1):
             hW=h-d-L
             if hW>H-hit or b-z<1+hW-slack:continue
             data=[int(k==j) for j in range(len(values))]+[b,g,h,d,L,int(d>0)]+I+O+[u*x for x in I]
             data+=[-v-w for v,w in zip(pair,e)]+[-sum(pair)-d]+[e[0]+e[1],e[0]+e[2],e[1]+e[2]]
             columns.append(data)
    return check(cert,row,columns,target+[-v for v in lower]+[-max(18-2*G,17-G,10*G-39)]+list(bound),maxeq)

n=ok=0
for line in open(f'onetotal-{H}.txt'):
 n+=1
 if solve(list(map(int,line.split()))):
    ok+=1;print(line,end='',flush=True)
print('rows',n,'positive',ok,file=sys.stderr)

