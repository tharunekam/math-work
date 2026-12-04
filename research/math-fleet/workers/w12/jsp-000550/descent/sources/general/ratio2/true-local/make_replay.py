from pathlib import Path
import ast,json
p=Path(__file__).resolve().parent
s=p.parent/'matching-descent'
directions={};embeds={};extra={}
for line in (s/'good.txt').read_text().splitlines():
    if line.startswith('DIRECTIONS '):
        q,i,ts=ast.literal_eval(line[11:]);directions[q,i]=ts
    if line.startswith('GOOD '):
        q,i,j,g,b,e,roots=ast.literal_eval(line[5:]);embeds.setdefault((q,i),[]).append([g,b,e,roots])
for line in (s/'high.txt').read_text().splitlines():
    if line.startswith('HIGH '):
        q,i,j,d,r,a,b=ast.literal_eval(line[5:]);extra.setdefault((q,i),[]).append([r,a,b])
ee=json.loads((s/'combined.json').read_text())
v=[]
for (q,i),ts in sorted(directions.items()):
    v.append([q,i,ts,embeds.get((q,i),[]),extra.get((q,i),[])])
(p/'replay_inputs.gp').write_text('{\nvrdata='+str(v)+';\nvrbases='+str([t['basis'] for t in ee])+';\n}\n')
