"""Targeted finite-signature probe; no all-length strategy theorem is claimed.

This file preserves the exact Python stdin body of the recorded 4,164-case
run. Every successful schedule is checked by the independent trace checker.
"""
import itertools,json,sys,time
from collections import defaultdict
sys.path.insert(0,'research592/frontier')
from asymmetric_schedule import solve_profiles
from gluing import verify_profiles
xs=[(1,2,3,2,2,1),(1,2,2,3,2,1),(1,2,3,3,2,1),(1,1,2,3,2,1),(1,2,3,2,1,1),(1,2,3,2,1,2,3,2,1)]
t0=time.monotonic(); total=0
for x in xs:
 q=x.index(max(x)); p=len(x)-1-x[::-1].index(max(x))
 groups=defaultdict(list)
 for y in itertools.product((1,2),repeat=len(x)-1):
  sig=(max(y),y[0],y[-1],y[q-1],y[q],y[p-1],y[p])
  groups[sig].append(y)
 for sig,ys in groups.items():
  if len(ys)<2: continue
  for yy in itertools.product(ys,repeat=3):
   if yy[0]==yy[1]==yy[2]: continue
   profiles=tuple((x,y) for y in yy)
   schedule,stats=solve_profiles(profiles,3);total+=1
   if schedule is None:
    data={'hypothesis':'shared X and equal (maxY,endpoints,adjacent Y at first/last maxX)','profiles':profiles,'signature':sig,'states':stats['currsize'],'tested':total,'elapsed':time.monotonic()-t0}
    open('research592/frontier/critical-feature-counterexample-draft.json','w').write(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data),flush=True);sys.exit(0)
   verify_profiles(profiles,3,schedule)
 print(json.dumps({'completed_x':x,'tested':total,'elapsed':round(time.monotonic()-t0,2)}),flush=True)
print(json.dumps({'no_counterexample_in_selected_families':True,'tested':total}),flush=True)
