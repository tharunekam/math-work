from pathlib import Path
from collections import defaultdict
import json,functools
p=Path(__file__).parent;rows=defaultdict(list)
for row in json.loads((p/'residual-models.json').read_text()):rows[row['c']].append(row)
code=['import SevenFiniteCore','namespace EricksonSevenFinite','set_option maxRecDepth 65536','set_option maxHeartbeats 0']
for c in sorted(rows):
    args=[];mask=0
    for q in rows[c]:
        a,b,d=q['sizes'];modes=','.join(map(str,q['modes']));bits=sum(1<<m for m in q['forbidden']);mask|=bits
        args.append(f'(checked (w:=⟨{a},{b},{d},⟨{modes}⟩⟩) (mask:={hex(bits)}) (by decide +kernel))')
    expr=functools.reduce(lambda a,b:f'(union {a} {b})',args)
    code.append(f'theorem cover_{c} : Covered {c} {hex(mask)} :=\n  {expr}')
head=code[:4];decls=code[4:];chunks=[]
for i in range(0,len(decls),8):
    name='SevenFiniteChunk'+str(i//8)
    chunks.append(name)
    (p/(name+'.lean')).write_text('\n\n'.join(head+decls[i:i+8]+['end EricksonSevenFinite'])+'\n')
code=['\n'.join('import '+n for n in chunks),'namespace EricksonSevenFinite']
code+=['def table : Array Row := #[\n'+',\n'.join(f'  ⟨{c},{hex(sum(1<<m for q in rows[c] for m in q["forbidden"]))},cover_{c}⟩' if c in rows else f'  ⟨{c},0,empty {c}⟩' for c in range(208))+'\n]','end EricksonSevenFinite']
(p/'SevenFiniteRows.lean').write_text('\n\n'.join(code)+'\n')
