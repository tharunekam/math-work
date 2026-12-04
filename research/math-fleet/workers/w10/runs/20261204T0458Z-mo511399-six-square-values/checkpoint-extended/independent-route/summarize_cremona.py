from collections import Counter
import hashlib,json,sys
from pathlib import Path
p=Path('cremona-bins');files=sorted(p.glob('intpts.*-pair4.json'));assert len(files)==50
stats=Counter();models={};sources={};pins=[]
for f in files:
 j=json.loads(f.read_text());stats.update(j['counts']);pins.append({k:j[k] for k in ['file','git_blob','content_sha256']});
 for ch in j['found']:
  for hit in ch['chart']['found']:
   key=tuple(hit['coeffs']);models.setdefault(key,set()).update(hit['x']);sources.setdefault(key,set()).add(ch['source'])
rows=[{'coeffs':k,'x':sorted(xs),'cremona_labels':sorted(sources[k])} for k,xs in sorted(models.items())];out={'source':'https://johncremona.github.io/ecdata/','commit':'6fedd3ab463a70e52061ebc0b04832ad19fd2e01','source_docs':'Table seven. Previously checked by Sage and Magma; the compiler describes the published lists as hoped complete. Only the supplied finite lists and combinations are used.','method':'Exact integral x on minimal model, all secant sum/difference x of pairs of listed non-2-torsion points and tangent doubles, all four branch choices and both orientations, all positivity-compatible base points for each four-coordinate gcd clique, direct square checks. Only curves with at least two observed integral branch roots retained; their third verified exactly.','bins':pins,'counts':dict(stats),'unique_models':rows,'maximum':max(map(lambda r:len(r['x']),rows),default=0)}
Path('cremona-intpts-summary.json').write_text(json.dumps(out,indent=2)+'\n');print(stats,rows)
