from fractions import Fraction as Q
from pathlib import Path
import re
here=Path(__file__).resolve().parent
rows=[list(map(Q,l.split()))for l in (here.parent/'algebra'/'weighted_seed_model.txt').read_text().splitlines()]
D=rows[0][0];x0,y0=rows[1];d=rows[2][1]-y0
s=(here/'corner2.log').read_text();chg=list(map(Q,re.findall(r'-?\d+(?:/\d+)?',s.split(' CHANGE ')[1].split(' RANK ')[0])));pts=list(map(Q,re.findall(r'-?\d+(?:/\d+)?',s.split(' BASIS ')[1].split(' TORS ')[0])));a,b,c,f=chg
root=[(a*a*x+b,a**3*y+c*a*a*x+f)for x,y in zip(pts[::2],pts[1::2])];assert all(y*y==x**3+16*d*d*D*D for x,y in root)
open(here/'corner2-model.txt','w').write(' '.join(map(str,[D,d,x0,y0]))+'\n'+'\n'.join(' '.join(map(str,pt))for pt in root)+'\n')
