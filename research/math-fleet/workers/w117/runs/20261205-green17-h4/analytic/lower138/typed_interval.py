"""Produce a signed-variable prefix-count encoding with certified interval lower bounds."""
from pathlib import Path
import argparse
p=argparse.ArgumentParser()
p.add_argument("n",type=int);p.add_argument("cap",type=int)
p.add_argument("mode",choices=["base","density"])
p.add_argument("output",type=Path)
args=p.parse_args();n=args.n;limit=args.cap+1;stride=limit+1
rows=[]
def red(i):return 2*i+1
def threshold(i,k):return 2*(stride*i+k)+2
def add(*xs):rows.append(xs)
for d in range(1,n):
    for a in range(n-2*d):add(*[-red(a+t*d) for t in range(3)])
for d in range(1,n):
    for a in range(n-16*d):add(*[red(a+t*d) for t in range(17)])
for i in range(n+1):
    add(threshold(i,0))
    for k in range(limit):
        if i<k+1:add(-threshold(i,k+1))
        add(-threshold(i,k+1),threshold(i,k))
for i in range(n):
    for k in range(limit):
        a,b,x,y=threshold(i,k+1),threshold(i,k),red(i),threshold(i+1,k+1)
        add(-a,y);add(-b,-x,y);add(-y,a,b);add(-y,a,x)
add(-threshold(n,limit))
checkpoints=[(17,1)]
if args.mode=="density":
    checkpoints.extend([(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)])
for length,count in checkpoints:
    for s in range(n-length+1):
        for k in range(limit):
            add(-threshold(s,k),threshold(s+length,min(k+count,limit)))
out=f"p cnf {threshold(n,limit)} {len(rows)}\n"+"".join(" ".join(map(str,r))+" 0\n" for r in rows)
args.output.write_text(out)
print(args.output,len(rows),len(out),flush=True)
