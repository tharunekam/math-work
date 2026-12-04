from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'algebra'))
from weighted_seed_control import seed_model
from group import plus
v,D,p0,p1,p2,K,m,prs,rows,roots=seed_model();assert m==3
G4=(F(133817294987016101005867419785197860,74063303587102199822581412515786801),F(52059599097677103929484366223511324472553315190701608,20156012532566883646446760021631062526066791809988951))
pts=[p0,p1,p2,G4];P='['+','.join('['+str(x)+','+str(y)+']'for x,y in pts)+']';s='default(parisizemax,160000000);\nD='+str(D)+'; E=ellinit([0,0,0,0,16*D^2]);P='+P+'; M=ellminimalmodel(E,&v);print("MODEL ",M[1..5]," CHANGE ",v," POINTS ",ellchangepoint(P,v));print("RANK ",ellrank(M,0,ellchangepoint(P,v))[1..3]," TORS ",elltors(M));\n';open('weighted999_base.gp','w').write(s)
