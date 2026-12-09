"""Emit small Lean certificates for an ordered stream of complete incidence forms."""
import json
from pathlib import Path
root = Path(__file__).resolve().parent
groups = json.loads((root/'rank-seven-witnesses.json').read_bytes())
def literal(row):
    return '['+','.join(map(str,row))+']'
for i,(core,words) in enumerate(groups):
    c = literal(core)
    m = f'E19OrbitCore{i:03d}'
    lines = ['import E19TwelveOrbit','namespace E19TwelveOrbit','set_option maxRecDepth 100000',
             'set_option maxHeartbeats 0',f'theorem core{i:03d} : CoreGood {c} :=',
             f'  all_classified (forms {c}) {literal(words)} (by decide +kernel)',
             f'#print axioms core{i:03d}','end E19TwelveOrbit']
    (root/(m+'.lean')).write_text('\n'.join(lines)+'\n')
print([(i,len(w)) for i,(_,w) in enumerate(groups) if w][:10])
