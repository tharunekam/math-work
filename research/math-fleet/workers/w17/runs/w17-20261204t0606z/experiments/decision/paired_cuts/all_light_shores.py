"""Integer exhaustive disjoint-light shore oracle; no real solver."""
from fractions import Fraction as F
import json
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16);ALL=65535
bits=lambda s:[i for i in V if s>>i&1]
def oracle(a,W,D):
 M=[0]*65536;Q=[0]*65536;linear=[0]*65536
 row=[sum(W[i][j] for j in bits(N[i])) for i in V];total=sum(row)
 for s in range(1,65536):
  b=s&-s;i=b.bit_length()-1;t=s^b
  M[s]=M[t]+a[i];Q[s]=Q[t]+2*sum(W[i][j] for j in bits(t&N[i]));linear[s]=linear[t]+row[i]
 cost=[total-2*linear[s]+2*Q[s] for s in range(65536)]
 big=10**100;val=[cost[s] if 2*M[s]<=D else big for s in range(65536)];arg=list(range(65536))
 for i in V:
  b=1<<i
  for s in range(65536):
   if s&b and val[s^b]<val[s]:
    val[s]=val[s^b];arg[s]=arg[s^b]
 winner=min((max(cost[s],val[ALL^s]),s,arg[ALL^s]) for s in range(65536) if 2*M[s]<=D)
 z,A,B=winner
 assert not A&B and 2*M[A]<=D and 2*M[B]<=D
 for s in [A,B]:
  assert cost[s]==sum(W[i][j] for i in V for j in bits(N[i]) if bool(s>>i&1)==bool(s>>j&1))
 return {'value_numerator':z,'A':A,'B':B,'mass_numerators':[M[A],M[B]],'cost_numerators':[cost[A],cost[B]],'light_sets':sum(2*m<=D for m in M)}
def run(t):
 a=t["weights"];D=t["weights_denominator"];W=[[0]*16 for _ in V];k=0
 for i in V:
  for j in range(i,16):W[i][j]=W[j][i]=t["M_upper_triangle_row_order"][k];k+=1
 r=oracle(a,W,D);r['cost_denominator']=t['denominator'];r['violates_hypothetical_all_shore_guards']=25*r['value_numerator']<=2*t['denominator']
 actual=oracle(a,[[x*y for y in a] for x in a],D);actual['cost_denominator']=D*D;actual['violates_hypothetical_all_shore_guards']=25*actual['value_numerator']<=2*D*D
 return {'weights':a,'weights_denominator':D,'moment':r,'true_products':actual,'target_verified':False}
if __name__=='__main__':
 import sys
 print(json.dumps(run(json.load(open(sys.argv[1]))),indent=2))
