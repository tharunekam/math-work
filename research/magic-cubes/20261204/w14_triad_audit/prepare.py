from pathlib import Path
from fractions import Fraction as F
import ast,json
here=Path(__file__).resolve().parent
src=here.parent/'w14_constructive'/'triad26'
raw=json.loads((here.parent/'algebra'/'highrank_points.json').read_text())
def gp(v):
    if isinstance(v,(list,tuple)):return '['+','.join(map(gp,v))+']'
    return str(F(v))
parts=[]
for rank in (7,9,10):
    a=json.loads((src/f'base{rank}.json').read_text());d=a['D'];pp=raw[str(d)]
    data=(src/f'nonthree{rank}.in').read_text().splitlines();d2,r,cap=map(int,data[0].split());assert d2==d and r==rank
    expected=[(4*F(x),8*F(y)+(4 if d%2 else 0)) for x,y in pp]
    assert expected==[tuple(map(F,s.split())) for s in data[1:]]
    lines=(src/'three.log').read_text().splitlines()
    chars=ast.literal_eval(next(l for l in lines if l.startswith('rank '+str(rank)+' ')).split('rows and det ',1)[1].rsplit(' ',1)[0])
    chars=[(int(tag=='good'),p,row) for tag,p,row in chars]
    parts.append([rank,d,pp,cap,a['primes'],a['alpha'],a['coeff'],a['tors'],a['ordinary'],a['published_forward_image_index'],chars])
(here/'inputs.gp').write_text('Cases='+gp(parts)+';\n')
