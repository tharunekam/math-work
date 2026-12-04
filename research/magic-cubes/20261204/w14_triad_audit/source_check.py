import json, re
from pathlib import Path
from fractions import Fraction
root=Path(__file__).resolve().parent.parent
txt=(root/'algebra/elkies_rogers.txt').read_text().replace('−','-')
stored=json.loads((root/'algebra/highrank_points.json').read_text())
for d,r in ((1144421889,7),(349043376293530,9),(137006962414679910,10)):
    block=re.search(rf'k\s*=\s*{d},\s*r\s*=\s*{r}\b(.*?)(?=k\s*=\s*\d+,\s*r\s*=)',txt,re.S)[1]
    out=[(Fraction(a),Fraction(b)) for a,b in re.findall(r'\((-?\d+(?:/\d+)?),\s*(-?\d+(?:/\d+)?)\)',block)[:r]]
    assert out==[tuple(map(Fraction,p)) for p in stored[str(d)]]
    print('published minimal coordinates matched in order',r,d)
