"""Extend a partial neutral cap by moving original frozen packets into its finite part."""
import argparse,json,time
from pathlib import Path
from boundary import PACKET
from adaptive_cap import holes,solve
from diagram_cap import blocked
from search_cap import HERE

def lift(C,es,k):
    old=holes(C,es);es=set(es)
    for j in range(k):es.update((C+8*j-a,C+8*j-b) for a,b in PACKET)
    assert holes(C+8*k,es)==old and not blocked(C+8*k,es,0)
    return C+8*k,es

def main():
 p=argparse.ArgumentParser();p.add_argument('Cs',type=int,nargs='+');p.add_argument('--per',type=float,default=1);p.add_argument('--out',default='lifted-seeds.jsonl');p.add_argument('--to',type=int,default=96);a=p.parse_args()
 for C in a.Cs:
  for budget in range(1,13):
   es=solve(C,set(),budget,a.per,473*C+budget)
   if es is None:continue
   h=sum(t for i,t in holes(C,es));co,e=lift(C,es,max(0,(a.to-C+7)//8))
   data={'C':co,'edges':sorted(e),'base_C':C,'missing_in':h};s=json.dumps(data)
   with open(HERE/a.out,'a') as f:print(s,file=f)
   print('lift',C,co,h,flush=True);break
if __name__=='__main__':main()
