#!/usr/bin/env python3
"""Positive-only lattice probe on ranked 25-coordinate classes. Every witness is checked over Z."""
import argparse,json,math,sys,time,itertools
from pathlib import Path
from core25 import stages

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--data',type=Path,required=True);ap.add_argument('--basis',type=Path,default=Path(__file__).with_name('remainder49-basis.json'));ap.add_argument('--first',type=int,default=0);ap.add_argument('--count',type=int,default=25);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--control',action='store_true');ap.add_argument('--profile',type=float,default=.18);ap.add_argument('--factor',type=float,default=1.55);ap.add_argument('--max-solutions',type=int,default=160);ap.add_argument('--seed',type=int,default=0);args=ap.parse_args();sys.path.insert(0,str(args.data));from exact_cvp import dot,orthogonal_rows;from modular_core import decode;from fpylll import IntegerMatrix,GSO,Enumeration,EvaluatorStrategy,LLL,BKZ;from fpylll.fplll.enumeration import EnumerationError
 from random import Random
 core,ids,w,gen=stages(args.data);q=dot(w,w);m=json.loads(args.basis.read_bytes());K=m['kernel'];bez=m['bezout'];assert m['weights']==w and m['remaining']==ids and dot(w,bez)==1
 if args.seed:
  order=list(range(len(w)));Random(args.seed).shuffle(order);Ki=IntegerMatrix.from_matrix([[row[i] for i in order] for row in K]);LLL.reduction(Ki);BKZ.reduction(Ki,BKZ.Param(block_size=35,max_loops=3));II=[order.index(i) for i in range(len(w))];K=[[row[i] for i in II] for row in Ki]
 D,H=orthogonal_rows(K);F=IntegerMatrix.from_matrix(K);G=GSO.Mat(F);G.update_gso();n=len(w);ways=[[1]+[0]*(2*n)]
 for _ in range(n):a=ways[-1];ways.append([z+(2*a[i-1] if i else 0)+(2*a[i-2] if i>1 else 0) for i,z in enumerate(a)])
 cof={}
 for b in range(2,52):
  N=sum(ways[n][:b+1]);var=(2*sum(ways[n-1][:b])+8*sum(ways[n-1][:b-1]))/N;cof[b]=(math.log(N)-.5*math.log(2*math.pi*var*q),var)
 W=[math.comb(147,i) for i in range(74)];T,h=0,1
 for _ in range(147):T,h=h,T+h
 tasks=[]
 for parent,code,c,o,U in gen():
  b=51-c;log,v=cof[b];tasks.append((log-U*U/(2*v*q),parent,code,c,U))
 tasks.sort(reverse=True)
 if args.control:tasks=[task for task in tasks if task[1:3]==(9148177288,8380932)]
 else:tasks=tasks[args.first:args.first+args.count]
 curve=[min(1.,args.profile+(len(K)-1-j)/(len(K)-1)) for j in range(len(K))];start=time.monotonic()
 with args.out.open('w',buffering=1) as log:
  for j,(_,parent,code,c,U) in enumerate(tasks):
   goal=(52 if args.control else 51)-c;r=[U*z for z in bez]
   for i in range(len(K)-1,-1,-1):v=-(2*dot(r,H[i])+D[i+1])//(2*D[i+1]);r=[x+v*z for x,z in zip(r,K[i],strict=True)]
   assert dot(r,w)==U;pt=G.from_canonical(tuple(r));enum=Enumeration(G,nr_solutions=args.max_solutions,strategy=EvaluatorStrategy.FIRST_N_SOLUTIONS)
   try:out=enum.enumerate(0,len(K),max(1.,goal*args.factor-U*U/q),0,target=pt,pruning=curve)
   except EnumerationError:out=[]
   best=None;win=None
   for dist,coeff in out:
    lat=F.multiply_left(tuple(round(z) for z in coeff));x=[a-b for a,b in zip(r,lat,strict=True)];assert dot(x,w)==U
    if max(map(abs,x))>2:continue
    cost=c+sum(map(abs,x));best=cost if best is None else min(best,cost)
    if cost<=(52 if args.control else 51):
     full=[0]*74
     for i,v in zip(core,decode(parent,15)+decode(code,10),strict=True):full[i]=v
     for i,v in zip(ids,x,strict=True):full[i]=v
     assert dot(full,W)==T and max(map(abs,full))<=2 and sum(map(abs,full))==cost;win=full;break
   rec={'positive_only':True,'control':args.control,'rank':None if args.control else args.first+j+1,'parent':parent,'second':code,'assigned_cost':c,'sampled_sphere_points':len(out),'best_box_cost':best,'elapsed':round(time.monotonic()-start,3),'witness':win}
   log.write(json.dumps(rec,separators=(',',':'))+'\n')
   if win is not None:print('verified witness',best,'control',args.control,flush=True);break
 print('positive probe done',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':main()
