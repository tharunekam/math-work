from pathlib import Path
import re,json
p=Path(__file__).resolve().parent
base=p/'research-notes/asymptotic'
seeds=['local-failure-thresholds','coarse-small-panel','small-probe-51','small-fine-probe-51','coupled-energy-handoff','energy-reflected-direct','medium-51-51','lattice-raw-price','lattice-joint-price','intersect-gain-verifier','energy-costs-capacity','energy-costs-joint','local-direct-score-dual','score-medium-55','sparse-five-55','exact-energy-path','lattice-small-high','lattice-small-low','intersect-raw-exceptions']
js={};data={}
def put(n):
 name=n if n.endswith(('.js','.json')) else n+'.js';f=base/name
 if name in js or name in data or not f.is_file():return
 s=f.read_text()
 if name.endswith('.json'):
  v=json.loads(s)
  if name=='inputs-58-60.json':v={'records':v['records'],'mediumShape':v['mediumShape']}
  if name.endswith('centered-esp-by-degree-21-169.json') or name.endswith('natural-normalized-21-169.json'):v={**v,'rows':[r for r in v['rows'] if r.get('n',r.get('order'))==51]}
  data[name]=v;return
 js[name]=s
 for k in re.findall(r"""require\(\s*["']([^"']+)["']\s*\)""",s):
  if k.startswith('./'):put(k[2:])
  elif k.startswith('..'):put(k)
for n in ['edge-gram51','edge-assignment','edge-assignment65','threshold-grid','threshold-module','past-assignment','past-assignment65','primitive-gram53','past-gram','gram-primitive-54','energy-costs-capacity','energy-costs-joint']+seeds+'primitive-assignment primitive-assignment65 primitive-gram primitive-case primitive-conditional direct-primitive-54 gram-primitive-54 medium-primitive-54 medium-joint-primitive54 joint-primitive-cells local-primitive-54 dense-local-primitive54 dense-lattice-small-high dense-lattice-small-low'.split():put(n)
for n in ['inputs-58-60.json','../../arithmetic/natural-normalized-21-169.json','centered-esp-by-degree-21-169.json']:put(n)
for f in base.glob('variance-51-51-*.json'):put(f.name)
out=p/'edge-v8.json';out.write_text(json.dumps({'sources':js,'data':data},separators=(',',':')));print(len(js),len(data),out.stat().st_size)
