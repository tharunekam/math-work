#!/usr/bin/env python3
"""Check a complete budget after joining both residue blocks, globally or per core.

Each path either exceeds the cost budget already, or is searched in an exact
integer sphere in the remaining affine kernel. The search checks every lattice
point found in that sphere against the original folded 74-coordinate problem.
"""
import argparse,collections,hashlib,json,subprocess,sys
from math import comb,isqrt
from pathlib import Path
from tempfile import TemporaryFile
from core25 import stages

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--data',type=Path,required=True);ap.add_argument('--basis',type=Path,default=Path(__file__).with_name('remainder49-basis.json'));ap.add_argument('--native',type=Path);ap.add_argument('--budget',type=int,required=True);ap.add_argument('--parent',type=int,nargs='*',default=[]);ap.add_argument('--skip-parent',type=int,nargs='*',default=[]);ap.add_argument('--min-assigned-cost',type=int,default=0);ap.add_argument('--max-assigned-cost',type=int,default=51);ap.add_argument('--known-min-odd',type=int,choices=(0,6),default=0);ap.add_argument('--out',type=Path);ap.add_argument('--replay',type=Path);args=ap.parse_args();sys.path.insert(0,str(args.data));from exact_cvp import dot,determ,orthogonal_rows;from modular_core import decode
 if not __debug__:raise SystemExit('Run with assertions enabled.')
 core,ids,w,rows=stages(args.data);raw=args.basis.read_bytes();m=json.loads(raw);K=m['kernel'];r=m['bezout'];n=len(K);assert m['weights']==w and m['remaining']==ids and dot(r,w)==1 and abs(determ(K+[r]))==1 and all(dot(k,w)==0 for k in K);D,H=orthogonal_rows(K);assert D[-1]==dot(w,w);F=[dot(r,h) for h in H];C=[[dot(k,h) for h in H] for k in K];W=[comb(147,i) for i in range(74)];T,fol=0,1
 for _ in range(147):T,fol=fol,T+fol
 cases=[];skipped=0;parents=set(args.parent);present=set();covered=set();filt=0;skipparents=set(args.skip_parent);assert 0<=args.budget<=51 and not parents.intersection(skipparents)
 for parent,code,origcost,odd,u in rows():
  if (parents and parent not in parents) or parent in skipparents:continue
  present.add(parent)
  if not args.min_assigned_cost<=origcost<=args.max_assigned_cost:filt+=1;continue
  covered.add(parent);rem=args.budget-origcost;rawodd=max(0,args.known_min_odd-odd)
  if rem<rawodd:skipped+=1;continue
  minodd=rawodd+(rem-rawodd)%2;rad=2*rem-minodd;cases.append((parent,code,origcost,odd,u,rad))
 assert (present==parents if parents else len(present)==358-len(skipparents))
 def exact(case):
  parent,code,cost,odd,u,rad=case;coord=[0]*n;nodes=leaves=0;wins=[]
  def walk(k,A,betas):
   nonlocal nodes,leaves;nodes+=1
   if A>rad*D[k]:return
   if k==0:
    leaves+=1;v=[u*r[i]+sum(y*l[i] for y,l in zip(coord,K,strict=True)) for i in range(len(w))];assert dot(v,w)==u and dot(v,v)==A
    if max(map(abs,v))<=2 and sum(map(abs,v))+cost<=args.budget:
     x=[0]*74
     for i,a in zip(core,decode(parent,15)+decode(code,10),strict=True):x[i]=a
     for i,a in zip(ids,v,strict=True):x[i]=a
     assert dot(W,x)==T and max(map(abs,x))<=2 and sum(map(abs,x))<=args.budget;wins.append(x)
    return
   j=k-1;den=D[k];beta=betas[j];span=isqrt(D[j]*(rad*den-A));lo=-((span+beta)//den);hi=(span-beta)//den
   for y in range(lo,hi+1):
    coord[j]=y;z=beta+y*den;a=D[j]*A+z*z;assert a%den==0;nb=betas if not y else [f+y*g for f,g in zip(betas[:j],C[j][:j],strict=True)];walk(j,a//den,nb)
  walk(n,u*u,[u*g for g in F]);return nodes,leaves,wins
 if args.native:
  with TemporaryFile('w+') as f:
   for row in [[n],D,F]+[C[j][:j] for j in range(n)]:f.write(' '.join(map(str,row))+'\n')
   for *_,u,rad in cases:f.write(f'{u} {rad}\n')
   f.seek(0);output=subprocess.run([str(args.native)],stdin=f,stdout=subprocess.PIPE,text=True,check=True).stdout
  counts=[tuple(map(int,l.split())) for l in output.splitlines()]
 else:counts=None
 dig=hashlib.sha256();totalnodes=totalpts=0;wins=[];nonempty=[];bycost={}
 for i,case in enumerate(cases):
  if counts is None:nodes,points,candidates=exact(case)
  else:
   nodes,points=counts[i];candidates=[]
   if points:
    n2,p2,candidates=exact(case);assert (n2,p2)==(nodes,points)
  if points:nonempty.append([case[0],case[1],points]);wins.extend(candidates)
  g=bycost.setdefault(str(case[2]),[0,0,0]);g[0]+=1;g[1]+=nodes;g[2]+=points
  dig.update(f'{case[0]}:{case[1]}:{case[4]}:{case[5]}:{nodes}:{points}\n'.encode());totalnodes+=nodes;totalpts+=points
 if counts is not None:assert len(counts)==len(cases)
 record={'basis_sha256':hashlib.sha256(raw).hexdigest(),'budget':args.budget,'known_min_odd_prerequisite':args.known_min_odd,'parent_codes':sorted(parents),'number_parent_classes':len(present),'checked_residual_classes':len(cases),'already_over_budget_or_odd_requirement':skipped,'total_nodes':totalnodes,'residual_lattice_points':totalpts,'nonempty_residual_classes':nonempty,'trace_sha256':dig.hexdigest(),'original_witnesses':wins,'status':'WITNESS' if wins else 'EXHAUSTED'}
 if args.min_assigned_cost or args.max_assigned_cost!=51 or skipparents:
  record.update(min_assigned_cost=args.min_assigned_cost,max_assigned_cost=args.max_assigned_cost,excluded_parent_codes=sorted(skipparents),available_rows_outside_cost_shard=filt,parents_represented_inside_cost_shard=len(covered),by_assigned_cost_counts_nodes_points=bycost)
 if args.out:args.out.write_text(json.dumps(record,separators=(',',':'))+'\n')
 if args.replay:assert record==json.loads(args.replay.read_bytes())
 print(json.dumps({k:record[k] for k in ('budget','number_parent_classes','checked_residual_classes','total_nodes','residual_lattice_points','status','trace_sha256')}),flush=True)
if __name__=='__main__':main()
