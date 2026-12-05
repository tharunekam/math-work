"""Generate the sound bitwise singleton fast path over the same tree index."""
from pathlib import Path
import sys
d=Path(__file__).resolve().parent;w=Path(sys.argv[1]);s=(d/'DenseTree.lean').read_text().replace('W40DenseTree','W40FastDenseTree')
a=s.index('def visit ');b=s.index('def query ',a);s=s[:a]+(d/'FastVisit.lean.in').read_text()+s[b:];(w/'FastDenseTree.lean').write_text(s)
for f,new in [('Geometry','FastGeometry'),('DenseActual','FastActual'),('Dense191','Fast191')]:
 s=(d/(f+'.lean')).read_text().replace('import DenseTree','import FastDenseTree').replace('import Geometry','import FastGeometry').replace('import DenseActual','import FastActual').replace('W40DenseTree','W40FastDenseTree')
 (w/(new+'.lean')).write_text(s)
