from pathlib import Path
import json,gzip,collections,hashlib
raw={}
for fn in ('anchored-N120000-fresh.tsv','anchored-N50000-X256-fresh.tsv','anchored-N17000-X4096-fresh.tsv'):
 for ln in Path('../independent-route',fn).read_text().splitlines():
  a,b,c,k,*xs=map(int,ln.split());raw.setdefault((a,b,c),set()).update(xs)
seen={}
for f in ('cf-inverse105-85.json','cf-followup120.json','cf-published120.json','fresh-four-refinements-cf100.json','fresh-rank4-cf80.json'):
 for x in json.loads(Path(f).read_text()):
  if x['status']=='exhausted_to_bound':seen[tuple(x['triple'])]=(x['all_positive_inputs'],x['xmax'])
for folder in ('hybrid-new-receipts','new-highrank-cf80','new-complement-cf60'):
 for f in Path(folder).glob('*.json'):
  x=json.loads(f.read_text());seen[tuple(x['triple'])]=(x['all_positive'],x['bounded_x'])
assert raw.keys()<=seen.keys()
entries=[dict(coefficients=k,inputs=sorted(raw[k]),all_positive=seen[k][0],bounded_x=seen[k][1]) for k in raw]
output={'models':len(entries),'min_bound':str(min(int(x['bounded_x']) for x in entries)),'multiplicity':collections.Counter(len(x['all_positive']) for x in entries),'additional_in_lower_bounds':[{**x,'extra':sorted(set(x['all_positive'])-set(x['inputs']))} for x in entries if set(x['all_positive'])-set(x['inputs'])],'rows':entries}
Path('767-bounded-crosscheck.json.gz').write_bytes(gzip.compress(json.dumps(output,separators=(',',':')).encode(),mtime=0))
print(output['models'],output['multiplicity'],output['min_bound'],'extra',len(output['additional_in_lower_bounds']))
