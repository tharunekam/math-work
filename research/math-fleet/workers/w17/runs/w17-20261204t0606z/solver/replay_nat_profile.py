from fractions import Fraction as F
import json
def replay(d):
 p=d['profile'];G=p['grid_denominator'];c=p['integer_vector'];N=d['neighbor_masks'];w=list(map(F,d['example']['weights']))
 assert len(c)==len(w)==len(N)==16 and all(type(x)is int and x>=0 for x in c)
 assert sum(c)==G//2 and G%2==0
 energy=sum(c[i]*c[j] for i in range(16) for j in range(16) if N[i]>>j&1)
 assert energy==p['ordered_integer_energy'] and 25*energy<=G*G
 assert all(F(c[i],G)<=w[i] for i in range(16)) and all(x>=0 for x in w) and sum(w)==1
 margin=min(w[i]-F(c[i],G) for i in range(16) if c[i])
 assert margin==F(p['minimum_positive_coordinate_margin'])
 return {'verified':True,'integer_vector':c,'sum':sum(c),'ordered_integer_energy':energy,'ordered_Q':str(F(energy,G*G)),'energy_gap':str(F(1,25)-F(energy,G*G)),'positive_coordinate_feasibility_margin':str(margin),'support':[i for i,x in enumerate(c) if x],'nonzero_coordinate_guards':sum(x>0 for x in c),'global_coverage':False}
if __name__=='__main__':
 import sys
 print(json.dumps(replay(json.load(open(sys.argv[1]))),indent=2))
