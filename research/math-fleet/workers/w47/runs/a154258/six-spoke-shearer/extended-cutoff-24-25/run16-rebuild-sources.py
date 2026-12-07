"""Reconstruct the run16 and run16b sources from the checksum-pinned run15 archive.
Run from model/; the complete prior archive supplies all inherited inputs.
This file creates sources only, never replaces pinned result data.
"""
from pathlib import Path
s=Path('refine_triples_run15.py').read_text()
s=s.replace('known={(r', '''for r in json.load(open("run15-triple-caps.json")):
 old[tuple(r["S"]),r["m"]]=(r["new"],2*r["m"]*prod(r["S"])*(r["end"]+1)+1)
known={(r''',1).replace('left=[(p,u)', 'known.add((0,(11,13,17,19,23,31)))\nleft=[(p,u)',1).replace('len(left)==15','len(left)==14').replace('run15-screen','run16-screen').replace("Path('run15-triple-caps.json').write_text", "Path('run16-triple-caps.json').write_text")
z=s.replace('known={(r', '''for r in json.load(open("run16-triple-caps.json")):
 old[tuple(r["S"]),r["m"]]=(r["new"],2*r["m"]*prod(r["S"])*(r["end"]+1)+1)
known={(r''',1).replace('run16-screen','run16b-screen').replace("Path('run16-triple-caps.json').write_text", "Path('run16b-triple-caps.json').write_text")
p=Path('run15-pair-split-orientation.py').read_text().replace("# Cases function",'''for row in json.load(open('run16-triple-caps.json')):
 s=frozenset(row['S']);i=int(row['m']==3);v=list(R[s]);assert v[i]==row['old'];v[i]=row['new'];R[s]=tuple(v)
# Cases function''',1).replace("('run15-split-census-0-14.json'", "('run15-pair-split-census-0-14.json','run15-split-census-0-14.json'",1).replace('for f in choices:\n  z=solve','for f in choices[:12]:\n  z=solve').replace('run15-pair-split-census-{a}-{b}.json','run16-pair-split-census-{a}-{b}.json')
q=p.replace('# Cases function', '''for row in json.load(open('run16b-triple-caps.json')):
 s=frozenset(row['S']);i=int(row['m']==3);v=list(R[s]);assert v[i]==row['old'];v[i]=row['new'];R[s]=tuple(v)
# Cases function''',1).replace('for f in choices[:12]:','for f in choices:').replace('run16-pair-split-census-{a}-{b}.json','run16b-pair-split-census-{a}-{b}.json')
for path,content in [('refine_triples_run16.py',s),('refine_triples_run16b.py',z),('run16-pair-split-orientation.py',p),('run16b-pair-split-orientation.py',q)]:
 f=Path(path)
 if f.exists():assert f.read_text()==content,path
 else:f.write_text(content)
 print('SOURCE MATCH',path)
