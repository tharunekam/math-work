"""Export untrusted branching hints from the separate fifteen-family search."""
from pathlib import Path
import json
import sys
base = Path(__file__).resolve().parent
original = base.parent / 'theory'
sys.path.insert(0, str(original))
code = (original / 'central5_solve.py').read_text()
def change(old, new):
    global code
    assert old in code
    code = code.replace(old, new)
change('counts=Counter()', 'counts=Counter(); hints={}')
change("counts['guard']+=1;return True", "hints[encoded] = (None, {}); counts['guard']+=1;return True")
change("counts['parity_line']+=1;return True", "hints[encoded] = (None, {}); counts['parity_line']+=1;return True")
change("counts['six_direct']+=1;return True", "hints[encoded] = (c, {}); counts['six_direct']+=1;return True")
change("counts['split']+=1", "hints[encoded] = (bestc, {}); counts['split']+=1")
change('if not prove(clip(R,np.asarray(h,dtype=np.int64))):return False', 'child = clip(R,np.asarray(h,dtype=np.int64)); hints[encoded][1][h] = child\n   if not prove(child):return False')
change(' return ok', ''' assert ok
 keys=list(hints); index={key:i for i,key in enumerate(keys)}
 root=tuple(sorted(tuple(row) for row in roots))
 return dict(root=index[root],rays=[[int(a) for a in row] for row in roots],nodes=[dict(six=c,children={','.join(map(str,h)):index[ch] for h,ch in children.items()}) for c,children in (hints[key] for key in keys)])''')
scope={'__name__':'hints_only'}
exec(compile(code, str(original/'central5_solve.py'), 'exec'), scope)
hints = [scope['run'](case) for case in range(15)]
(base/'hints.json').write_text(json.dumps(hints,separators=(',',':'))+'\n')
