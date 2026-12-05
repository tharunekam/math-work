"""Check the two free generators in the presence of rational four-torsion."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json,sys
from local_rank import insert
from integral_classes import mask
root=Path(__file__).resolve().parent
abc=[3,10,253];e=(-30,-759,-2530);A=-sum(e);B=e[0]*e[1]+e[0]*e[2]+e[1]*e[2];P=[(Q(-2460),Q(17010)),(Q(-2280),Q(29250))]
T=(Q(e[0]),Q(0));U=(Q(e[1]),Q(0));H=(Q(1320),Q(-103950));x,y=H;m=(3*x*x+2*A*x+B)/(2*y);xd=m*m-A-2*x;assert (xd,m*(x-xd)-y)==T and U!=T
# Orders of reduction at 13 and 17 give a torsion order dividing eight. H and U generate all eight elements.
S=[-1,2,3,5,7,11,23];basis={};words=[]
for x,y in [H,U]+P:
 assert y*y==prod(x-r for r in e)
 m=[mask(x-r if r!=x else prod(r-z for z in e if z!=r),S) for r in e[:2]];w=m[0]+(m[1]<<len(S));words.append(w);insert(basis,w)
assert len(basis)==4
result=dict(abc=abc,torsion_order=8,torsion_generators=[[str(v) for v in H],[str(v) for v in U]],double_first=[str(v) for v in T],independent_words=words,rank_lower=2);print(result);(root/'prescribed-half.json').write_text(json.dumps(result)+'\n')
