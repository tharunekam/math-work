from pathlib import Path
from itertools import combinations
from collections import Counter
import hashlib,json
from glue import materialize
from verify_positive import run
bs=[tuple(map(int,l.split())) for l in Path('root-directions.txt').read_text().splitlines()]
s=json.loads(Path('sections.json').read_text());t=json.loads(Path('template.json').read_text())
physical,strict=materialize(bs,s);expected,summary=run(s,t,bs);assert physical==expected
# Every one of the 26 physical lines of every external plane is supplied by
# a rooted chart. Each underlying direction pair determines at most one such
# chart, so it can be identified directly by the endpoint pair.
owners={tuple(sorted(p)):i for i,b in enumerate(bs) for p in combinations(b,2)}
sections=[]
for P in s:
 pts=[2*abs(x)-1+(x<0) for x in P];out=[]
 for tri in t:
  line=tuple(sorted(pts[i] for i in tri));d=[(x+1)//2 for x in line]
  ks={owners[tuple(sorted(pair))] for pair in combinations(d,2)};assert len(ks)==1;out.append(ks.pop())
 assert len(set(out))==26;sections.append(out)
Path('section-root-blocks.json').write_text(json.dumps(sections,separators=(',',':'))+'\n')
Path('ambient-lines.txt').write_text(''.join(' '.join(map(str,l))+'\n' for l in physical));summary.update(all_208_external_lines_supplied_by_rooted_charts=True, distinct_directions_in_eight_projections=len(set(abs(x) for P in s for x in P)), covered_direction_pairs=len(owners))
summary['input_sha256']={f:hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in ['root-directions.txt','sections.json','template.json','ambient-lines.txt','section-root-blocks.json']}
Path('checked.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary['rooted_planes'],summary['ambient_lines'],summary['triangle_hulls_verified'],summary['missing_pairs'])
